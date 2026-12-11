# Peripheral spectrum of the clean dual-unitary strip

PC-4582 asks for both registered transfers, all local dimensions and all widths, with a single full-measure set of gate parameters at each local dimension. Exact-number and theorem-name searches in the Physics Commons issues returned no submissions. The paper defining the transfers constructs the pairing vectors, and the later lecture notes state the generic exhaustiveness problem. [Registered problem](https://openrsi.foundation/openrsi-physics/#commons/p/PC-4582) · [Official issue search](https://github.com/OpenRSI-Foundation/physics-commons/issues?q=%22PC-4582%22+OR+%22PC-004582%22) · [Bertini, Kos and Prosen](https://arxiv.org/abs/1909.07407) · [Bertini, Section 3.1.1](https://arxiv.org/abs/2601.22375)

The argument below works with the coefficients in the registered `transferMatrix`. The finite numerical check compares both registered vertex formulas with the factorization on several dimensions and widths. [Check](check_transfer.py) · [Output](transfer_check.txt)

## The transfer as a dephasing channel followed by a rotation

Write the single gate as $U=(A\otimes B)S D(C\otimes E)$, with $D=\exp(iJZ\otimes Z)$ and $Z_{jj}=j-(d-1)/2$. Identify a boundary vector with an operator on $2x$ sites, with the two indices of a folded label giving its row and column. Each row vertex is the conjugation by an ordinary gate on a memory site and one physical site. With memory indices $w,e$ and physical indices $s,n$, the first and last halves use matrix entries $U_{(s,w),(e,n)}$ and $\overline{U_{(s,e),(w,n)}}$, respectively. Inserting the two endpoint identity vectors contracts the input memory against $I/d$ and traces out its output.

The original vertex entries therefore give the following two ordinary gates, in the memory–site order.

$$
G_L=(C^{\mathsf T}\otimes E^{\mathsf T})D(B^{\mathsf T}\otimes A^{\mathsf T}),\qquad
G_R=(\bar B\otimes E^*)\bar D(\bar C\otimes A^*).
$$

Order the left sites from outside to inside, then read the right sites in mirror order. A basis state has labels $s=(a,b)$ with $a,b\in\{0,\ldots,d-1\}^x$ in this order. Set $e_j=2j-d+1$ and $K=\exp(iJZ/2)$. The left-half memory gate at label $a_i$ is $C^{\mathsf T}K^{e_{a_i}}B^{\mathsf T}$. Let $L(a)$ be the product of these gates with the last interaction on the left. The right-half memory gates are the adjoints in the reverse order. Hence the memory unitary controlled by $s$ is

$$M_s=L(b)^*L(a).$$

Apart from the outside physical rotations, tracing out the memory gives entrywise multiplication by $g_{st}=d^{-1}\operatorname{tr}(M_t^*M_s)$. Call this map $\mathcal D$. If $\mathcal A$ is conjugation by $A^{\mathsf T}\otimes \overline{A^{\mathsf T}}$ independently on every mirror pair, and $\mathcal E$ is its counterpart with $E$, the transfer is $\mathcal E\mathcal D\mathcal A$. Conjugating this linear map by $\mathcal E$ gives $\mathcal D\mathcal Q$, where $\mathcal Q=\mathcal A\mathcal E$ is conjugation by $(Q\otimes\bar Q)^{\otimes x}$ with $Q=A^{\mathsf T}E^{\mathsf T}$. Both outer rotations fix every registered pairing vector.

The column coefficients become the row coefficients of $S\bar U S$. This changes the local factors to $(\bar B,\bar A,\bar E,\bar C)$ and replaces $J$ by $-J$. Conjugation and permutation preserve the local Haar laws, and negation modulo $8\pi$ preserves the phase law.

## The memory words

Put $R=B^{\mathsf T}C^{\mathsf T}$. Up to conjugation by $B^{\mathsf T}$, if $a=b$ then $M_s=I$. Otherwise let $k$ be the largest index with $a_k\ne b_k$. After cancelling the equal inner factors, the remaining word is

$$
K^{-e_{b_1}}R^{-1}\cdots K^{-e_{b_{k-1}}}R^{-1}
 K^{e_{a_k}-e_{b_k}} R K^{e_{a_{k-1}}}\cdots R K^{e_{a_1}} .
$$

The central phase exponent is nonzero. Adjacent identical rotation letters can accumulate when an outside phase exponent is zero. Expanding the accumulated rotation powers retains exactly $k-1$ negative rotation letters followed by $k-1$ positive rotation letters. This recovers the zero exponents as well as the nonzero ones, including those at the two ends. The reduced word thus determines $k$, the ordered pairs $(a_i,b_i)$ for $i<k$, and $a_k-b_k$. For $i>k$ the pairs are equal and do not enter the word. In particular, equal words have the same $a_i-b_i$ at every position.

For every $d\ge2$, there is a choice of $(R,J)$ at which any nontrivial reduced word is nonscalar. Restrict to the first two adjacent spin weights. Up to a scalar, choose the phase matrix there as $\operatorname{diag}(1+2i,1-2i)/\sqrt5$ by choosing the ratio of its two eigenvalues. Choose the rotation on that block to be $\left(\begin{smallmatrix}1&2\\-2&1\end{smallmatrix}\right)/\sqrt5$, and extend it by the identity. Take the adjoints for the inverse letters. Strip the common scaling from each letter and reduce the Gaussian integer matrices modulo the homomorphism $i\mapsto2$ into $\mathbb F_5$. All four images have rank one. Every product of two images of letters with no immediate cancellation is nonzero. Writing each as a column times a row, a reduced nonempty string has product equal to the outermost column and row times the product of the intervening nonzero scalar contractions. Its reduction has rank one, hence the original word cannot be scalar. The finite-field reasoning applies to any length of reduced word. [Lean certificate](submission/Solution.lean#L111)

For each nontrivial reduced word, its being scalar is the common vanishing of the off-diagonal entries and the diagonal differences. These are real-analytic functions of $(R,J)$, and the preceding matrices show that at least one is nonzero somewhere. A nontrivial real-analytic function on the connected manifold $U(d)\times\mathbb R$ has a null zero set for Haar–Lebesgue measure, by applying the Euclidean theorem in analytic charts with smooth Haar density. Taking the union over reduced words gives the projective freeness condition almost surely. Since $B$ and $C$ are independent Haar matrices, $R$ is Haar. Thus for almost every gate the equality $|g_{st}|=1$ holds exactly when the reduced memory words coincide, in which case $g_{st}=1$. Indeed equality in Hilbert–Schmidt Cauchy–Schwarz means that the two unitary matrices differ only by a scalar. Projective freeness then forces equality of the words. [Analytic zero-set theorem](https://arxiv.org/abs/1512.07276)

## A local commutant condition holds generically

For almost every $Q\in U(d)$, the complex Lie algebra generated by $Z$ and $QZQ^*$ contains $\mathfrak{sl}_d(\mathbb C)$. One finite witness criterion uses the first upper diagonal $X$ of $QZQ^*$. It is a linear combination of successive applications of $\operatorname{ad}_Z$ to $QZQ^*$, by polynomial interpolation on the finitely many integer differences of the diagonal of $Z$. The lower diagonal $X^*$ belongs for the same reason. Write $X=\sum_j c_j E_{j,j+1}$ and $H=[X,X^*]$. If all $c_j$ are nonzero and the adjacent differences of $H$ are distinct, interpolation under $\operatorname{ad}_H$ separates each adjacent matrix unit, in both directions. Commutators give all off-diagonal units and diagonal differences.

The criterion is nonzero on some unitary. Let $Q=\exp(\varepsilon F)$ where $F$ is real skew symmetric with entries $F_{j,j+1}=2^j$ and $F_{j+1,j}=-2^j$. Then $c_j/\varepsilon\to 2^j$ as $\varepsilon\to0$. Dividing the adjacent differences of $H$ by $\varepsilon^2$ gives limits $2\cdot 4^j-4^{j-1}-4^{j+1}$ with a missing term at either endpoint interpreted as zero. In dimensions at least three the first value is $-2$, the interior values are $-(9/4)4^j$, and the last is positive. In dimension two there is only one adjacent difference. This exhibits the analytic nonvanishing conditions for each $d$. Since $A$ and $E$ are independent Haar matrices, $Q$ is Haar.

On one mirror pair, $Z\otimes I-I\otimes Z^{\mathsf T}$ acts on $M_d(\mathbb C)$ by commutation with $Z$. A matrix commuting with this operator and its conjugate by $Q\otimes\bar Q$ commutes with the action by commutator of every matrix. The joint weights of the diagonal matrix units force each off-diagonal matrix unit to be an eigenvector of the commuting map. Brackets of opposite matrix units give diagonal differences and show that opposite units have the same eigenvalue. Additivity of the diagonal differences gives the same eigenvalue for all off-diagonal units and all diagonal differences. The image of the identity commutes with every matrix, so it is scalar. The commutant on the pair is therefore the span of the identity and the rank-one projector $P=|\Omega\rangle\langle\Omega|$ for $|\Omega\rangle=d^{-1/2}\sum_j|j,j\rangle$.

For an operator on the strip, fix the row and column labels outside a single mirror pair. The resulting matrix slice has the single-pair commutation property. At the first pair, sampling the same off-diagonal label in the row and column gives the coefficient of the identity on that pair. Sampling two distinct diagonal labels and multiplying by $d$ gives the coefficient of $P$. Both resulting operators satisfy the slice conditions on every remaining pair. Induction on the width then gives the span of $P_S=\prod_{i\in S}P_i$ over every subset of the mirror pairs.

## Eliminate every nonsuffix product

Let $X$ be a peripheral eigenoperator of $\mathcal D\mathcal Q$. The rotation $\mathcal Q$ is a Hilbert–Schmidt isometry. The entrywise map $\mathcal D$ has $|g_{st}|\le1$ and preserves the norm of an operator only when all of its nonzero entries lie in the equal-word blocks. It is the identity on those entries. Hence $\mathcal QX$ and $X$ both lie in these blocks, $\mathcal QX=z X$, and $X$ commutes with the differences $Z\otimes I-I\otimes Z^{\mathsf T}$ on each mirror pair and their conjugates by the independent pair rotations. The preceding commutant calculation gives $X=\sum_S c_S P_S$. All these terms are fixed by $\mathcal Q$, which gives $z=1$.

For a nonsuffix $S$, choose $i\in S$ and $j>i$ with $j\notin S$. Test the following matrix entry of $X$. At each position in $S$ choose different diagonal labels for the row and column, for instance $(0,0)$ and $(1,1)$. At every position outside $S$ choose the same off-diagonal label for the row and column, for instance $(0,1)$. This entry is $d^{-|S|}c_S$, since a missing projector at an index in $S$ or an extra projector outside $S$ makes the entry zero. The innermost unequal physical pair in each of the two configurations is at an index $k\ge j$. The two configurations differ at the outer position $i<k$. Their memory words differ, so this entry must vanish. Hence $c_S=0$.

Conversely, a suffix product $P_S$ has matrix entries only when the outer configurations agree and the paired physical labels within the suffix are equal in both configurations. Their memory words coincide, so $\mathcal D$ fixes the product. The pair rotations fix it as well. Under boundary vectorization the suffix products are exactly scalar multiples of the registered `pairingVector`s. The freeness condition works for all word lengths, and the local commutant condition is independent of width. Intersecting these full-measure sets with their images for the column transfer proves the claimed simultaneous spectral description.

[Complete Lean proof](submission/Solution.lean) · [Axiom audit](lean_audit.txt)
