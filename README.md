# PC-4582 · Peripheral eigenvectors of clean dual-unitary circuits

The Lean proof establishes the registered statement for every local dimension at least two. For Haar–Lebesgue almost every gate, the nonzero peripheral eigenvectors of both transfer matrices, at every width, are exactly the nonzero vectors in the registered pairing space. They lie at eigenvalue one. [Physics Commons problem](https://openrsi.foundation/openrsi-physics/#commons/p/PC-4582)

- [Lean submission](submission/Solution.lean)
- [Registered checker result](check_output.txt) and [120-second rerun](check_output_120s.txt)
- [Mathematical proof](Proof.md)
- [Work log](log.md)
- [Code for the finite transfer check](check_transfer.py) and [its output](transfer_check.txt)

## Reproduce verification

Use the Lean 4.35.0 environment from the task, including Mathlib revision `56a005855ea17e0b0958f73ec801ae140b0a1679`. The verifier was run with CPython 3.10.12 on Ubuntu 22.04 under WSL. Set `verifier` to the downloaded task's `tasks/PC-004582/tests/verifier` directory and `repo` to this repository's absolute path.

The unmodified checker returned `valid: true`, level A, milestone L4, and score 1 in 195.94 seconds with a 240-second comparator timeout. The task lists a 120-second limit. Both local runs with that limit timed out. The checker and submission were identical across the runs.

```sh
cd "$verifier"
LEAN_CHECK_TIMEOUT=240 timeout 255s python3 -I check.py "$repo/submission"
```

The registered setup in the Lean file is attributed to Physics Commons (OpenRSI-Physics), problem PC-4582. The proof uses Mathlib. The original construction of the pairing vectors and the open question are credited in the mathematical proof. [Task package](https://huggingface.co/datasets/OpenPhysics-Bench/physics-commons-tasks/tree/d27b2359ba5cd1c8291485ee6e480ddabbf9a15a/tasks/PC-004582)
