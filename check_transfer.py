"""Compare the registered folded strip with its controlled-memory factorization."""

from itertools import product

import numpy as np


def random_unitary(d, rng):
    entries = rng.normal(size=(d, d)) + 1j * rng.normal(size=(d, d))
    basis, triangular = np.linalg.qr(entries)
    diagonal = triangular.diagonal()
    return basis @ np.diag(diagonal / abs(diagonal))


def tensor_product(factors):
    result = np.ones((1, 1), dtype=complex)
    for factor in factors:
        result = np.kron(result, factor)
    return result


def phased_swap(d, phase):
    weight = np.arange(d) - (d - 1) / 2
    indices = np.arange(d * d).reshape(d, d)
    result = np.zeros((d * d, d * d), dtype=complex)
    result[indices.T, indices] = np.exp(1j * phase * np.outer(weight, weight))
    return result


def append_vertex(circuit, vertex, site, d, width):
    batch = circuit.reshape((d,) * (2 * width + 1) + (-1,))
    contracted = np.tensordot(vertex, batch, axes=([2, 3], [0, site + 1]))
    return np.moveaxis(contracted, 1, site + 1).reshape(circuit.shape)


def registered_strip(gate, d, width, column):
    gate = gate.reshape(d, d, d, d)
    if column:
        left = gate.transpose(3, 2, 0, 1).conjugate()
        right = gate.transpose(0, 2, 3, 1)
    else:
        left = gate.transpose(2, 3, 1, 0)
        right = gate.transpose(1, 3, 2, 0).conjugate()
    circuit = np.eye(d ** (2 * width + 1), dtype=complex)
    for site in range(2 * width):
        circuit = append_vertex(circuit, left if site < width else right, site, d, width)
    return circuit


def controlled_strip(local, d, width, phase):
    a, b, c, e = local
    weights = np.arange(d) - (d - 1) / 2
    blocks = [c.T @ np.diag(np.exp(1j * phase * j * weights)) @ b.T for j in weights]

    def path(word):
        unitary = np.eye(d, dtype=complex)
        for index in word:
            unitary = blocks[index] @ unitary
        return unitary

    physical_dim = d ** (2 * width)
    controlled = np.zeros((d, physical_dim, d, physical_dim), dtype=complex)
    for i, word in enumerate(product(range(d), repeat=2 * width)):
        left, right = word[:width], word[width:]
        controlled[:, i, :, i] = path(reversed(right)).conj().T @ path(left)

    pre = tensor_product([a.T] * width + [a.conj().T] * width)
    post = tensor_product([e.T] * width + [e.conj().T] * width)
    return (
        np.kron(np.eye(d), post)
        @ controlled.reshape(d * physical_dim, d * physical_dim)
        @ np.kron(np.eye(d), pre)
    )


def check(d, width, seed):
    rng = np.random.default_rng(seed)
    a, b, c, e = [random_unitary(d, rng) for _ in range(4)]
    phase = rng.uniform(0, 8 * np.pi)
    gate = np.kron(a, b) @ phased_swap(d, phase) @ np.kron(c, e)
    dimensions = d ** (2 * width)
    for column in (False, True):
        direct = registered_strip(gate, d, width, column)
        if column:
            transformed_local = [unitary.conjugate() for unitary in (b, a, e, c)]
            echo = controlled_strip(transformed_local, d, width, -phase)
        else:
            echo = controlled_strip((a, b, c, e), d, width, phase)
        defect = np.max(abs(direct - echo))
        assert defect < 2e-13, defect
        blocks = direct.reshape(d, dimensions, d, dimensions)
        if dimensions <= 16:
            transfer = sum(
                np.kron(blocks[i, :, j, :], blocks[i, :, j, :].conjugate())
                for i, j in product(range(d), repeat=2)
            ) / d
            values = np.linalg.eigvals(transfer)
            assert np.count_nonzero(abs(abs(values) - 1) < 2e-10) == width + 1
        print(f"d={d}, width={width}, column={column}, factorization defect={defect:.2e}")


if __name__ == "__main__":
    for dim, width in ((2, 1), (2, 2), (2, 3), (3, 1), (3, 2), (4, 1)):
        check(dim, width, 4582 + dim + width)
