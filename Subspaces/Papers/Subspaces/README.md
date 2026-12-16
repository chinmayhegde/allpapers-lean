# Fast Recovery from a Union of Subspaces

[Original paper (2016)](https://chinmayhegde.github.io/assets/papers/structured_subspaces.pdf) · [Project](../../README.md) · [Statement map](../../Coverage.md) · [Declaration index](../../Inventory.md)

## Source audit · 2026-12-16

The SHA-256 digest of the consulted PDF is `e6f0ac63e6ec83952328aff994ac4857ad0faab975868dd077026b1308c1366d`. The comparisons below use PDF page numbers. Run `python3 scripts/check_paper.py` from the Subspaces folder.

### Algorithms 1 and 2, Theorems 5, 9, 10, 16 and 17

[Models](Models.lean) represents Definitions 2–4 with real finite-dimensional inner product spaces, a set of subspaces and pointwise comparisons with every candidate. This avoids assuming an argmax exists. `SumOf` counts summands with repetition. The previous [sequential construction](Main.lean) is valid but follows a different recursion. `treeHead` implements Algorithm 2, with depth zero corresponding to the printed t = 1.

**Theorem 16 fails for the norm convention of Definition 4.** In [two_lines](Counterexamples.lean), take the whole space as comparator and the 81 coordinate lines as outputs. Choosing a largest coordinate guarantees a = 1/9. For the all-ones input of norm 9, any pair of lines captures at most √2. The printed ratio 2a − 2a√a + a² requires 13/9 > √2. This rules out even an optimal pair. Page 17 treats a as an energy fraction. The guaranteed energy fraction is a².

The projection gain in [Main](Main.lean) gives the corrected norm ratio √(a² + a²(1−a)²). While below 1−ε, the squared ratio increases by at least (aε)² per level. Thus Theorem 10 still holds. For a = min(cH,1) and n = ⌈1/(aε)²⌉, [arbitrary_head](Recovery.lean) gives a sum of 2ⁿ outputs, 2ⁿ base calls and 2ⁿ−1 merges. Each merge takes one residual projection and one sum construction. Repeating spaces pads smaller intermediate models to the same size. This is an oracle cost bound and its constant can be very large.

[Iteration](Iteration.lean) starts Algorithm 1 at zero, proves feasibility at every step, forms the actual adjoint proxy and derives both projection errors from the joint-model RIP. The earlier trajectory proof required per-step data. The new proof derives it from the model oracles. The following source issues affect the argument.

- **Lemma 12, p. 13.** Equation (7) fails for the identity map, zero subspace, δ = 0 and input 1. The ambient defect has norm 1. `projected_bounds` proves (5) and (6) and replaces I by the projector in (7).
- **Lemma 13 and Theorem 9, pp. 13 and 8.** Set X = I, both outputs equal to the whole line, cH = cT = 1, δ = 9/10, target and initial iterate zero, noise 1. These satisfy RIP and both oracle guarantees. Then η₀ = −4/5 and √(1−η₀²) = 3/5. Both right sides are negative, as checked by [negative_capture](Counterexamples.lean). The repaired bounds require 0 ≤ η₀ < 1.
- **Claim 14, p. 14.** Take η₀ = x = w = 0, z = −1 and y = 1. The conclusion reads 1 ≤ −1. Also, squaring a negative lower bound in the printed proof is invalid. The tangent estimate uses z ≥ 0 and 0 ≤ η₀ < 1, allowing η₀z−w to be negative. In the application y is the missed norm and z is the full norm. The sentence after the claim reverses them.

[Recovery](Recovery.lean) derives positivity of η₀ from contraction. Corollary 15 uses the defined real domain of (17) and the logarithms, with a natural ceiling clamped at zero for small signals. The printed loop makes t+1 updates. The proof bounds the geometric sum by inequalities. The all-n estimate also covers zero noise.

For Theorems 5 and 17 let s = (1/(4(1+cT)))²/6 and n = ⌈1/(a s)²⌉. Taking δ ≤ s and a boosted head of ratio 1−s gives η ≤ 1/2. Theorem 17 uses 2ⁿ copies of the joint model. For the page 16 output models with i tail and j head summands, Theorem 5 uses 1+i+2ⁿj summands. Each update uses one forward map, adjoint and tail call, plus 2ⁿ base head calls. The finite budget uses the signal norm and positive noise norm as in the source. An input-only stopping rule and finite exact noiseless termination remain outside these results.

### Low rank, Theorems 6 and 18

The old map linked Theorem 6 to a Gaussian finite-family embedding. Its actual conclusion is algorithmic low-rank recovery. [LowRank](LowRank.lean) corrects this mapping. On p. 21, (cH,cT,δ) = (0.9,1.1,0.1) gives η > 1.68, contradicting the stated η < 0.9. With (0.99,1.1) and 0 ≤ δ ≤ 0.02 the proof gives η < 0.9 and the corresponding noise bound under uniform head and tail hypotheses. This identifies an error in the substitution, leaving the qualitative theorem unresolved.

For Theorem 18, columnwise projection onto the space spanned by the returned orthonormal vectors gives the Frobenius projection. Parseval and exchange of the column and basis sums give the Rayleigh energy identity on p. 21. On the joint event (3)–(4), the spectral comparator inequality and ordering of the squared singular values give both approximation ratios. Fact 11's sampler, the 99/100 event, spectral optimality, rank-model instantiation, adaptive failure budget and runtime are still required.

### Histogram tails, Lemmas 20–22 and Theorems 23 and 7

[Histogram](Histogram.lean) converts (24) to (25) by Pythagoras. For a partition with a nonconstant block, two entries differ by at least Δ. The two residual coordinates differ by the same amount, so Δ ≤ 2‖b−P b‖ ≤ d‖b−P b‖. The minimum uses absolute differences as printed on p. 23. For constant data the minimum is empty and we use 1 since every block fits. At price D/(2k), D = Δ²/d², an exact comparator of cost at most k gives error at most D/2. The proof on p. 24 displays D²/2 instead. The gap forces zero error and cost at most αk.

**Algorithm 3, line 9.** Put 10 on the first row of a 2 × 2 grid and −10 on the second. Take α = k = 1 and ν = 3/2. The initial price is 12.5 and the printed right endpoint is 40. For all prices p in [0,40] every constant fit costs at least 400+p while a horizontal split costs 2p. [endpoint_failure](Histogram.lean) checks these inequalities for every constant value. An exact oracle can always return the split. It fails the initial cost test, every midpoint is over budget and the final output still costs 2 > 1.5.

The repaired endpoint is (‖b‖²+D)/((ν−1)k). Equation (25) rules out excess cost there against any feasible comparator W. After the exact-fit test fails, its squared error E is at least D. Bisection preserves (ν−1)lk ≤ E and cost at most ναk on the right. A ceiling log₂ of the initial width times k/(ξD), clamped below by zero, suffices. The algorithm takes one initial query, at most that many midpoint queries and one final query. The proof needs no monotonicity or tie-breaking rule. It gives squared loss at most (1+1/(ν−1)+ξ)E. Taking ν = 1+1/ε and ξ = ε gives Theorem 7's norm guarantee for hierarchical competitors. The fast oracle and the fourfold tiling reduction remain open.

### Histogram heads, Lemma 24

[Windows](Windows.lean) checks a counterexample to Algorithm 5, line 16. In a four-leaf star, give weight one to the center and last leaf and zero elsewhere. The tour starts at the center. First-visit scores are supported at positions 0 and 7 of nine. With s = 3 every linear window of length six scores at most one, below 6/5. The problem already occurs for nonnegative weights.

Given the tour, pad the root once to obtain a cycle of length 2|V|. Maximize the sum of **distinct** vertex weights over cyclic windows of length 2s. Every vertex belongs to at least 2s windows by counting starts around one occurrence. For nonnegative weights, averaging gives the required fraction. Each window has a spanning tree and at most 2s distinct vertices. The sign condition is essential for this averaging step.

### Lemma 25 and the four-piece issue on pp. 28–30

On an n × n grid, d = n². [Grid](Grid.lean) builds a hierarchical histogram by cutting a rectangle horizontally or vertically into nonempty children. A leaf spans its indicator. [SplitEnergy](SplitEnergy.lean) proves additivity of squared projection norms on disjoint children. Write E for this energy.

Algorithm 5 line 11 and the proof on p. 29 count four boundary **cuts** as four **pieces**. A subtree of r actual splits has r+1 leaves when the artificial root is absent. Replacing an interior rectangle by a histogram with i leaves can cost i+4 pieces in all. The [surround](Grid.lean#L96) construction includes the outside strips and skips empty ones.

On p. 30 the proof of Theorem 26 uses peak squared entry ≤ optimal energy for k ≥ 4. [four_failure](Interior.lean) disproves that step at k = 4 on the unit center spike in a 3 × 3 grid. Each split along the center path separates at most one of its four axial neighbors. With at most three splits some neighbor must have the same fitted value as the center. The residual is strictly positive, so the captured energy is strictly below one. [pixel](Plans.lean) proves five pieces always suffice. This counterexample concerns the proof step. The allowed output budget in Theorem 26 is larger.

**Exact fraction with revised pruning.** [Fringe](Fringe.lean) avoids both the window score and split counting problems. Start with m leaves, 1 ≤ s ≤ m, and target T = s E/m. Maintain m T ≤ s E for the current tree.

- When m > 3s, descend to a minimal subtree with more than s leaves. Its size i satisfies s < i ≤ 2s. If it reaches T, surround it. Otherwise collapse it to one leaf. The new tree loses at least s leaves and at most T energy, preserving the invariant and at least s leaves.
- When 2s < m ≤ 3s, use threshold m−2s instead. The subtree and the collapsed remainder each have at most 2s leaves. Their energies sum to at least E ≥ 2T, so one works.
- When m ≤ 2s the whole tree suffices.

Thus the original fraction and 2s+4 piece bound hold by a different selection rule. The proof gives existence and does not certify the O(d) runtime of FindSubhistogram.

### Theorem 26 and Algorithm 4

[Plans](Plans.lean) proves finiteness and constructs an exact maximizer satisfying (24) at all nonnegative prices, for any α ≥ 1. [Head](Head.lean) works with **any** such oracle. For n,k ≥ 1 and 0 < τ < 1, its output has at most 4αk/τ+4 leaves and at least (1−τ)H energy for every feasible k-piece comparator of energy H.

Normalize price by t = λ/α and put A = αk. For the response energy h and size m, (24) gives h ≥ H+t(m−A). Return a single leaf for zero input. Otherwise accept the price-zero answer if m ≤ 2A/τ. If it exceeds the cap, [bisect](PriceSearch.lean) between 0 and ‖x‖²/A. The upper endpoint is under budget by comparison with one leaf. After j = ⌈log₂(2d/τ)⌉ steps, keep the best of three candidates.

1. The five-piece peak candidate captures at least ‖x‖²/d. If this fails to cover H, the final bracket [l,u] satisfies (u−l)A ≤ τH/2.
2. If lA ≤ τH/2, the right response captures at least H−uA ≥ (1−τ)H.
3. Otherwise trim the left response with s = ⌊2A/τ⌋. [Harvest](Harvest.lean) combines child residuals of at most s leaves each, collapsing a block only when it has more than s leaves and falls below target. It gives fraction s/(m+s), sufficient here because sτ ≥ (1−τ)2A. [Density](Density.lean) proves the rounding and both endpoint estimates.

[QueryTree](QueryTree.lean) represents this search by a decision tree with at most j+3 oracle calls, including the two endpoint re-queries. Its evaluation equals the proved map for every oracle. The tree allows noncomputable selection of pruning witnesses and exact real comparisons. This establishes query complexity only. The fast oracle and total runtime in Theorem 26 remain unverified.

### Theorems 7, 8 and 28

[GridTail](GridTail.lean) lifts (24) using minimum representing cost and obtains a positive squared residual gap by finiteness. [ProjectionPair](ProjectionPair.lean) gives both projection maps for 0 < ε < 1. With the exact oracle the norm factors are 1−ε and 1+ε, with respective budgets 4K/ε+4 and (1+1/ε)K. For hierarchical comparators K = k. For k arbitrary rectangles, even overlapping, [Refinement](Refinement.lean) cuts at the endpoints on both axes, proving K = (2k+1)². The cited 4k conversion for tilings on p. 22 and near-linear implementation remain gaps. In particular the finite oracle and gap construction may require exhaustive search.

[Dictionary](Dictionary.lean) encodes a rectangle by four endpoints in {0,…,n}. Its indicator spans the same line as the normalized nonempty tile. Empty codes allow padding. Every hierarchical k-piece model embeds in such a span, and arbitrary tilings are included by their tile indicators. The dimension is at most k and there are at most (n+1)^(4k) ordered codes. For 0 < δ ≤ 2 and failure tolerance ρ > 0, a normalized dense Gaussian map with positive row count at least

    128 log((n+1)^(4k) 40000^k · 2/ρ) / δ²

has simultaneous RIP on all these spans with failure probability at most ρ. Theorem 28 remains partial because the bound lacks the sharper log(d/k) dependence and the construction lacks O(d log d + k² polylog d) multiplication.
