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

The earlier weighted oracle in [Main](Main.lean) saw just the remaining masses. An arbitrary head oracle can depend on signs. [Boost](Boost.lean) calls H on the signed residual itself, records exactly t oracle calls and unions, and proves membership in the downward closure of the t-fold union. Raising the actual ℓp norms to power p gives the mass inequality. The proof recovers the printed p-th root for every real p ≥ 1. Equation (25) advances the exponent from i−1 to i, despite the i+1 printed in the final display.
[Access](Access.lean) proves the time part of Theorem 18 in a unit-cost random-access model. A head computation reads coordinates, makes internal steps, emits indices and halts within T steps on each input. The wrapper uses initially clear address marks, with constant-time tests and insertions. It zeros a read only if its address was marked before the current call. Emissions are buffered until the call ends, then replayed in reverse, marking and appending only fresh indices. This avoids a dense scan even for sublinear T. The simulation charges for repeated outputs as well as reads and proves at most 7tT steps for t calls. The model counts access to an explicitly enumerated support and excludes bulk input operations or compressed outputs.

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

### CEMD supports and Algorithm 5, pp. 23–27

Write W = w+1 for the paper's column count, n = Wh and k = sW. Definition 22 requires exactly s occupied rows in every column. A signal or head output may use a subset of such a support.

**Theorem 23 needs an additive term.** The last simplification on p. 24 drops O(k) even at B = k. For h = 2, s = 1, any W, the two constant rows are different allowed supports, yet k log(B/k) is zero. These examples meet the width condition as W grows. [Counting](Counting.lean) checks this family and encodes the first column, the sw signed moves and one slack bin. For integer B ≥ 0 the count is at most binom(h,s) binom(sw+B,sw) 2^(sw). For s > 0 the log is at most

    s(1 + log(h/s)) + k(1 + log(1+B/k) + log 2).

This keeps the intended O(k) conclusion when B = O(k) and W dominates log h. For real B the sampling proof rounds up.

**Theorem 24 requires capacity.** The union of a one-site support with itself on a 1×1 grid cannot be completed to two rows. If the output model is implicitly restricted to admissible parameters, s₁+s₂ ≤ h is precisely that restriction. Under it [Completion](Completion.lean) proves the inclusion in the downward closure with budget B₁+B₂. Overlaps can vary by column, so one must construct a completion.

[Unstack](Unstack.lean) preserves every visited site of arbitrary overlapping paths at no increase in total movement. Minimize a weighted movement cost with earlier transitions strictly more expensive, within the original total cost and retaining distinct first rows when present. At a collision, delaying one arrival by one column saves its incoming movement and adds at most that amount later. Optimality forces both paths to have been stationary there, hence identical and stationary back to the start. Among minimizers maximize the last column's distinct rows. Any duplicate there could be moved as a whole constant path to an unused row. Apply this argument in reverse and then forward. The second pass preserves a distinct first column and so rules out collisions everywhere. Sorting the rows then uses the already proved matching inequality.

**Theorem 26 holds despite a proof gap.** Zeroing weights does not force disjoint chosen paths. On a zero grid with two rows and s = 2, choosing the same constant path twice is legal. [Greedy](Greedy.lean) uses the completion above, bounding total movement by the sum of the floored quotas and hence by ⌈Hₛ⌉B. Only the comparator paths need be disjoint. Sort them by decreasing movement. Comparator i fits the i-th quota, and its mass still missed at the end is at most that greedy step's gain. The gains telescope, so missed mass is at most captured mass. This gives **half** the optimum p-th power mass and implies the printed quarter-mass result for all real p ≥ 1, including signed inputs.

**Theorem 27 needs the state at budget zero.** [Program](Program.lean) tabulates optimal suffixes from each start row and remaining budget, reversing the direction of the source recurrence. For quota b, charge h(b+1) initial writes and wh(b+1)(h+1) subsequent tests and writes, with a shared backpointer per cell. [Budgets](Budgets.lean) checks the table trace for every selected path and budgets a grid pass, start selection, pointer walk and marks. The total is at most 7sn(B+1)h in these units. This recovers O(snBh) for positive integral B. Definition 22 explicitly permits B = 0, where there is still work. This model uses unit-cost arithmetic on weights and array accesses.

### Search and uniform recovery, pp. 3–4, 8, 32–33

**Theorem 36.** [Budgets](Budgets.lean) bounds the total solver queries by 2 + the nonnegative ceiling of (log(n³/δ) + log(M/m))/log 2, including the exact test, midpoint tests and terminal query. Here m lower-bounds positive masses and M bounds all masses. The positive-total case uses (33). Zero total is handled separately. Solver time remains open.

**Theorem 1 and Fact 6.** [Sampling](Sampling.lean) proves the ℓ₂ estimate for every iterate under the explicit joint RIP and oracle conditions of Corollary 19. It includes geometric convergence at zero noise. The ℓ₁ branch and full efficiency claim remain open. The uniform sampling lemma gives a sufficient row count for arbitrary finite support covers with a failure probability parameter. It uses normalized independent Gaussian entries. The general sub-Gaussian claim is outside this proof.

**Theorem 37.** [Oracles](Oracles.lean) instantiates the tail at c = 4 and δ = 2 in Corollary 35, hence factor 2 and budget 2B. The head compares against the join of this tail model and the target. Its input has **2s** rows per column, so we use 3B⌈H₂ₛ⌉ for the output budget. Applying Theorem 26 at this sparsity does not by itself justify the paper's use of log s + 1. We require 2s ≤ h and count products of the families in the RIP event directly. This avoids any capacity condition on the union of all t boosts.

For positive row count m, the matrix is iid N(0,1/m). Fix the algorithms before drawing the matrix. With RIP tolerance 1/100 and the Corollary 19 boost count t, the failure probability is at most ε under the explicit row threshold in [theorem37](Sampling.lean). One good matrix works for all eligible signals and all noise vectors. Every iterate fits the 2B model. The error at step i is at most ρⁱ‖x‖ + C‖e‖ with 0 < ρ < 1 and explicit C. For positive noise the bound becomes (1+C)‖e‖ from the logarithmic iteration count onward. This stopping budget uses signal and noise norms.

[Rate](Rate.lean) proves a sufficient threshold without binomial coefficients. For s ≥ 1 take the log-count bound above at B replaced by ⌈3B(2+log(2s))⌉ and call it E. It suffices to take

    m ≥ 128 · 100² · ((2+2t)(E + k log 40000) + log(2/ε)).

This keeps the linear term missing from the printed simplification, including at s = 1 where log s vanishes. The proof supplies neither finite exact termination for noiseless data nor the printed total time. In particular, (33) uses the dynamic range of the current tail input. Replacing it by the unknown signal's dynamic range across all iterations would need a separate argument.

## Remaining scope

RIP-1 (Fact 15, Lemma 16, Theorem 17) and general integral flow existence (Fact 28) are unmapped. See the [statement map](../../Coverage.md) for partial claims. The changes above extend the previous Lean results. The counterexamples concern the source statements or proof steps identified above.
