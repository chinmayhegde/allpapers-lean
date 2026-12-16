# Approximation Algorithms for Model-Based Compressive Sensing

[Original paper](https://arxiv.org/pdf/1406.1579) · [Statement map](../../Coverage.md) · [Declaration index](../../Inventory.md)

## Source review · 2026-12-16

The consulted PDF has SHA-256 `756ced6d3c10a7af66052dcbec87302a41997733e39ec38d9f202313be452942`. All page references use this version. Run `python3 scripts/check_paper.py` in ApproxModels.

### Coordinate models and AM-IHT, pp. 7–14

[Supports](Supports.lean) implements the downward closure in Definition 2 and takes unions of the original allowed supports. It quantifies over every signal, with outputs in the downward closures of the oracle models as in Definitions 7–8. Coordinates are indexed by an arbitrary finite type. A head may report zero entries, so its returned set can strictly contain the support of its masked vector. [IHT](IHT.lean) proves that removing those entries preserves head quality. This matters for the missed component and the least-squares support.

- **Fact 4.** The paper defines the column submatrix on page 6. Its Gram operator acts on the selected coordinates. The last two expressions on page 7 give x the wrong dimension unless the support is full. [fact4](CoSaMP.lean) uses the coordinate subspace, isometric to that smaller domain. Extending the Gram matrix by zeros while keeping the ambient identity would fail on every omitted unit coordinate for δ < 1.
- **Lemmas 9–10.** The old [proxy_error](Main.lean) already required the local RIP. Now `lemma9` derives it from the global model condition at every iterate, including zero initialization and cancellation in the residual. `lemma10` applies the projected proxy comparison twice and a two-dimensional Cauchy inequality. This gives (9) even without its first nonnegative noise summand, which we restore for literal comparison.
- **Theorem 11 and Corollary 12.** Algorithm 1 uses the actual adjoint, head mask and tail mask. The proof supplies the head, tail and projection comparisons to the older one-step theorem. The result uses the printed α and β. We use nonnegative approximation factors as intended in Section 7 and the real domain of the formulas, including α₀ < 1 for the denominator. As in the source, δ is nonnegative. Contraction implies α₀ > 0. The ceiling is clamped at zero for small signals. The bound holds from that count onward, including the printed loop's extra update. Positive noise is needed in the logarithm. The one-step estimate holds also at zero noise.

### AM-CoSaMP, pp. 15–16

[CoSaMP](CoSaMP.lean) projects the data onto the image of the merged coordinate space and chooses a preimage there. This constructs a least-squares fit and proves the comparison against every merged-support competitor. Under joint RIP with δ < 1 the restricted map is injective, so the fit is unique. Algorithm 2 starts at zero and uses the actual nonzero supports of the head vector and previous iterate.

**Theorem 13 omits the positivity condition of Lemma 10.** Take one coordinate, full supports, identity sensing and exact oracles, both ratios one, δ = 3/5, target zero and noise one. These satisfy the stated RIP and oracle assumptions. At the first update the fit and output are one. Yet α₀ = −1/5 and [negative_beta](CoSaMP.lean) verifies β < 0, giving a negative bound even for a nonnegative error. With 0 < α₀ < 1 the new proof obtains the stated contraction and a smaller noise coefficient by dropping the positive β₀/α₀ contribution. This issue does not affect the positive-capture regime.

### BoostHead, pp. 20–22

The earlier weighted oracle in [Main](Main.lean) saw just the remaining masses. An arbitrary head oracle can depend on signs. [Boost](Boost.lean) calls H on the signed residual itself, records exactly t oracle calls and unions, and proves membership in the downward closure of the t-fold union. Raising the actual ℓp norms to power p gives the mass inequality. The proof recovers the printed p-th root for every real p ≥ 1. Equation (25) advances the exponent from i−1 to i, despite the i+1 printed in the final display. Theorem 18 remains partial for machine time. The call count alone does not bound the cost of materializing residuals for a sublinear oracle.

[Threshold](Threshold.lean) uses the paper's γ and the ceiling plus one in Corollary 19. With δ in [0,1), γ < 1 implies δ < 1/(1+cT). Since the logarithm of 1−cH² is negative, the extra call gives a strict inequality. The improved ratio exceeds γ and is below one. The resulting contraction and explicit noise constant apply with exactly the boosted RIP model and the logarithmic positive-noise budget.

### Constrained earth mover tails, pp. 28–33

[Transport](Transport.lean) uses w+1 columns for w transitions. Each column lists s distinct rows in increasing order. An integral unit-capacity flow is represented by those occupied rows and a permutation between each pair of consecutive columns. This is the layered representation, with one incoming and outgoing unit per occupied site. The implicit edges to source and sink are free. Identity permutations give ordered paths. This representation handles any s that fits in h rows.

**Lemma 31.** Decompose each row distance into threshold crossings. For sorted matching, all crossings at any one threshold have the same sign. Any permutation has the same signed sum, so triangle inequality proves optimality of the sorted matching. The occupied site map is injective. Its node costs therefore sum to minus captured mass. The identity holds for general weights, in particular |X|ᵖ.

**Lemma 32 needs two corrections.** [Certificates](Certificates.lean) verifies both on two-by-two grids.

1. With both rows occupied and zero prices and data, a swap gives an optimal flow with crossing edges. Uncrossing can preserve cost. The corrected statement replaces an optimal flow by a sorted optimum on the same sites.
2. Equation (32) minimizes over the budget-constrained model. At zero price and one occupied row per column, diagonal unit masses give loss zero on the diagonal. Every zero-budget path stays in one row and misses at least one unit. The correct minimum is unrestricted in transport budget. [uncross](Transport.lean) proves the comparison against every such competitor.

**Lemma 33 and Theorem 34.** [Prices](Prices.lean) constructs an optimizer by finite minimization. All guarantees hold for any optimal solver, including ties. With D equal to the number of columns times h² and m the minimum positive mass, price m/(2D) gives loss at most m/2 against an exact feasible support. Positive loss is at least m. This forces exactness, then optimality gives feasibility. For zero input we use m = 1, since the minimum is empty and every support fits.

The claimed initial strict inequality at the zero-price endpoint on page 31 can fail if a zero-price optimizer already meets the budget. Instead, [Tail](Tail.lean) maintains (d−1)λᵣ EMD(R) ≤ loss(R) for each feasible comparator R. This holds at zero price. The high-price endpoint at total mass has zero transport cost for positive total mass, by integrality and comparison with constant paths through each selected column. The algorithm follows the printed midpoint tests. The width bound and EMD(R) ≤ D give the stated two cases without assuming B ≤ D. Exact early return always meets case 2, even if it misses the lower budget bound in case 1.

**Corollary 35 and Theorem 36.** [tail_oracle](Certificates.lean) specializes to signed arrays, proves the masked residual identity and takes the real p-th root. The search trace bounds midpoint and endpoint queries by one plus the nonnegative ceiling of log₂(total mass / tolerance), in addition to the initial query. The efficient augmenting-path implementation and its time analysis are still open. Finite minimization establishes existence only.

## Remaining scope

The sampling theorems, RIP-1, support counting and addition, CEMD head algorithm, general flow integrality and full recovery complexity require separate work. See the statement map for exact labels.
