# On The Computational Complexity of Self-Attention

[Original paper (2023)](https://arxiv.org/pdf/2209.04881) · [Lean source](Main.lean) · [Index](../../README.md)

[Statement map](../../Coverage.md#attention) · [Declaration index](../../Inventory.md#attention)

## Boolean reductions and attention decoders

The lemmas `tvpp`, `bhf` and `bhc` verify the Boolean coordinate reductions. The result `window` treats an explicit mask, `rbf` rescales a bounded integer distance kernel and `theorem6` propagates additive and relative entry error before the value product. Polynomial attention uses the ordered tensor representation, including normalized output.

## Theorems 1 and 2, TVPP reductions

The unnormalized gadget constructs two query blocks and zero/one values. The decoder allows additive and relative error simultaneously. The softmax decoder uses the complementary values. Both proofs exhibit scales with strict separation for thresholds at least one and relative error below one.

## Polynomial attention in Section 5

[Arithmetic.lean](Arithmetic.lean) defines a real arithmetic program. Each wire is a function on the entire input space, so the instruction sequence cannot depend on the particular entries. Addition, multiplication and division each cost one. A division requires its denominator to be nonzero throughout the chosen domain. Scalar constants and reads are free. The input store may be exactly the query, key and value coordinates.

[Main.lean](Main.lean) proves the following bounds for $d=d_q≥1$ and $v=d_v$. The cost includes forming the ordered tensor entries, the key table shared by all queries, the output rows and the normalization.

| Claim | Arithmetic gates, at most | Scope |
| --- | --- | --- |
| Lemma 4 | $n d^p v(2p+5)$ | All columns of the monomial kernel times the value matrix |
| Lemma 5 | $n d^p (2p+5)$ | All monomial row sums |
| Theorem 5 | $n d^p v(2(p+1)(2p+6)+1)$ | Normalized polynomial on its domain |
| Corollary 1 | Same as Theorem 5 | Coefficients $1/r!$ for $0≤r≤p$ |

For fixed degree these are the stated orders. The denominators matter. With one query and key, dot product $-1$ and $p=1$, the Taylor row sum is zero. The theorem `zero_mass` checks this example. The normalization results cover inputs on which division is defined. They make no uniform approximation claim about the exponential kernel.

## Cyclic reduction in Appendix F

[Blocks.lean](Blocks.lean) proves that the cyclic shifts cover each ordered block pair exactly once. For $1≤k≤n$, the cost of the $k$ calls with per-call budget $Ckn^{2-ε}$ is at most

$$
Ck^2 n^{2-ε} ≤ C(kn)^{2-ε/2}.
$$

The arXiv v1 intermediate expression $O(kn^{2-ε/2})$ drops a factor. The lemma `missing_factor` gives arbitrarily large violations of that comparison at $ε=1$, with $n$ a square and $k=n-1$. The [published Appendix F](https://proceedings.mlr.press/v201/duman-keles23a/duman-keles23a.pdf#page=21) already uses the corrected parentheses. Charging against the combined input size $kn$ restores the desired exponent saving. The bound assumes each batch budget includes preparing the inputs and reading its answer.

## Sliding windows, arXiv Theorem 3 and published Theorem 6

[Appendix B](https://arxiv.org/pdf/2209.04881#page=12) and the [ALT version](https://proceedings.mlr.press/v201/duman-keles23a/duman-keles23a.pdf#page=17) inspect the first $n$ even centers of an alternating sequence. At $w=4m$ the radius is $2m$. Center $2i+2$ sees odd positions $2j+1$ only for $i+1-m≤j≤i+m$. Even allowing arbitrary labels and an unlimited sequence, there are at most $2mn$ slots for $k^2=4mn$ required pairs. [Window.missed](Window.lean) proves noncoverage for every positive compatible size. This invalidates that proof step. It does not disprove the time lower bound.

The replacement splits both sides into $q$ groups of $m$ vectors. For each ordered pair of groups place its $m$ alternating A/B pairs consecutively. All pairs within that block are visible. With A values zero and B values one, query A and scale B by $C$. The sum in `output` removes the zero terms, retaining every visible B including neighbors in other blocks. [Window.sliding](Window.lean) proves threshold detection even with simultaneous additive $b≥0$ and relative $0≤μ<1$ errors. One visible witness suffices. Without one, every retained term is at most $e^{C(t-1)}$. The decoder uses the conservative total B count $q^2m$, avoiding a boundary correction.

For sequence length $L=2q^2m$, $Lw=8(qm)^2$. [Window.rectangular](Window.lean) bounds $Lw^{1-ε}$ by $8(qm)^{2-ε/2}$ for $1≤q≤m$. Here $\log(qm)$ and $\log w$ are comparable. The main statement and Appendix B differ in both exponent and dimension condition. This verifies a finite reduction and budget inequality. The SETH transfer, bit costs, padding and unrestricted window regimes remain partial. The dense softmax theorem does not depend on this schedule.

## Repeated theorem number

[Section 5, PDF page 8](https://arxiv.org/pdf/2209.04881#page=8) and [Appendix G, PDF page 16](https://arxiv.org/pdf/2209.04881#page=16) both use the heading **Theorem 5**. The former is the polynomial upper bound. The latter is a conditional lower bound for the Gaussian distance kernel with additive error at most $(n+2)^{-2d}$. The lemma `additive_rbf` proves separation for the additive threshold, including equality at the tolerance. For integer distances, $C=2\log(n+2)$ and $t≤d$, a row with all distances at least $t$ has approximate sum at most $(n+1)e^{-Ct}$. A single distance less than $t$ lifts the approximate sum strictly above that quantity. The conditional complexity lower bound remains open.

## Scope and limitations

The lower-bound arguments still require a computational model, bit costs, the transfer from SETH, parameter and padding arguments, and the general window regime. The arithmetic upper bounds do not estimate finite-precision error.

Build from the repository root with `lake build Papers.Attention.Main`.

The SHA-256 digest of the consulted PDF is `35fd02e25cf6a2e3c28ef6bb83e47c61f8788dab1920068cb54802d889fff1f0`.
