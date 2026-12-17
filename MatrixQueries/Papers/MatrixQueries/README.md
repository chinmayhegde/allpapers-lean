# Query Efficient Structured Matrix Learning

[Paper](https://arxiv.org/pdf/2507.19290) · [Coverage](../../Coverage.md) · [Declarations](../../Inventory.md) · [Audit](../../verification.txt)

## Source comparison · 2026-12-16

The PDF has SHA-256 digest `89abbfa2fb2fda847b93dba18b27c8277cb1c16fc587463ab012ea7f993ab67f`. Page links use PDF numbering. The earlier [Gaussian proof](Sketch.lean) and [conditional comparisons](Main.lean) remain available. The new proofs use the paper's sign distribution and derive the estimates below from finite sums.

[Uniform](Uniform.lean) defines probability as the average of an indicator over a finite type. For signs we take the full type of Boolean tables, so every bit pattern has equal probability. Nested function types represent independent blocks. The proofs factor products by summing over every table. Matrix rows and columns may be indexed by any finite types. Theorems about selection use a nonempty finite family with arbitrary ties. The budgets below are sufficient lower bounds on integer query counts. Rounding up gives the stated rates for family size k ≥ 2. For k = 1 simply return the sole candidate without queries.

## Fact 1 and Claim 1 · page 6

**Source error at large δ.** For any proposed c > 0, set ε = 1/4 and δ = exp(−1/(32c)). The printed lower bound on the number of columns is 1/2. For the row [1,1] one sign column gives norm 0 or 2, both outside the required interval about √2. [one_column_failure](SignSketch.lean) checks probability one of failure. The issue arises from quantifying over the entire open unit interval for δ.

**Correction.** [Bits](Bits.lean) pairs tables differing at one coordinate. [Quadratic](Quadratic.lean) bounds the exponential of a squared sign sum by averaging over the two signs and using cosh(u) ≤ exp(u²/2). Removing a coefficient x increases the current tilt v by 2v²x². The proof controls this change for both signs of the initial tilt. Jensen with weights proportional to row energy handles the dependence between rows. [SignSketch](SignSketch.lean) then gives failure at most 2 exp(−ℓε²/32), hence strictly below δ for ℓ ≥ 32 log(4/δ)/ε². [scaled_energy](Reuse.lean) verifies the 1/√ℓ normalization.

[sign_select](Selection.lean) needs only ℓ right products of A. The residual identity computes each sketched difference from the same returned table and known candidates. Simultaneous squared-error accuracy ε/4 gives norm factor 1+ε with failure strictly below δ for ℓ ≥ 512 log(4k/δ)/ε². This closes the earlier distribution and strict-probability gaps.

## Claim 2 and Theorem 3 · pages 7–12

**Algorithm 1.** [filter_success](Filter.lean) takes the intersection of its T filters, so every surviving candidate is certified. For positive integers ℓ and T it suffices that

- ℓε² ≥ 1152 log(8T/δ),
- ℓTε² ≥ 1152 log(8k/δ).

With probability greater than 1−δ the fixed comparator survives and every survivor has error at most (1+ε)M. This includes M = OPT = 0, where the printed ratio is undefined. The paper spends δ twice and uses unrounded iterated logs. The correction splits the failure budget and keeps positive logarithmic floors. For T of order log k / log log k at large k, rounding ℓ up to satisfy both constraints gives O(log k · log(8/δ)/ε²) products. [Batches](Batches.lean) uses a one-sided lower tail before taking the T-th power, avoiding a factor of 2 per block.

**Algorithm 2.** [detect](Filter.lean) establishes the right-sketch inequalities for a whole family in one iteration. The event holds simultaneously for any subset chosen from those data. [left_reuse](Reuse.lean) bounds failure in (4) by the size bound on the complete transcript union times the single-test probability. All other coins can be drawn first. The eventual transcript may depend on the left sketch. This covers arbitrary finite tables of tests determined independently of the left sketch.

[Sampling](Sampling.lean) derives the exact miss probability for uniform sampling without replacement. For a fixed history with nonempty C and H ⊆ C of relative size at least a > 0, drawing min(q,|C|) representatives misses H with probability at most exp(−qa). [shrink](Reuse.lean) proves the deterministic implication of (13) and (14) for a rejected filter. [accuracy](Main.lean) checks the final minimax comparison.

### Adaptive search and the query bound · December 16

[Draws](Draws.lean) realizes uniform sampling without replacement by giving each iteration an independent row of random subsets indexed by the current pool. Only the entry for the actual pool is read. This finite product is a probability space, not a table that has to be materialized. The marginal proof handles the different sample spaces for different pool sizes.

[Decision](Decision.lean) and [Round](Round.lean) compute the best sampled representative for each sketch and the minimax output using actual Frobenius distances. A rejected sketch leaves strictly fewer than a 1/d fraction whenever all large filters have been hit and the representative estimates are accurate. [Loop](Loop.lean) implements the adaptive loop with one shared left sketch. It indexes independent rows in reverse order. The proof first fixes every right sketch satisfying simultaneous detection and survival. At a fixed pool, a union bound covers sampling misses and the left estimates for at most q representatives on each of r sketches. A failed continuation can follow any of r rejected filters. Summing over these children works without ever conditioning the left sketch on the selected pool. The bound for t rounds is

    t(2r·p(n) + k·p(nr)) + (r+1)^t r (exp(−q/d) + 2q·p(m)),
    p(b) = exp(−b(ε/16)²/32).

Here k is the family size, n is the width of one right batch and m is the left width. The optimal candidate remains in the pool on good events, while k < d^t precludes t successive rejections. The proof works also at zero error. Empty-pool behavior is arbitrary on bad events only. [Budget](Budget.lean) allocates δ/4 to each of the four failure terms. This fixes the source proof's final 1−4δ bookkeeping.

**Query access.** [Queries](Queries.lean) constructs a decision tree before seeing any right products. The m left products give all representative scores by commuting the two sketch operations. The minimax distances cancel the target. A rejection uses only the n products for that selected filter. The depth index bounds right batches by t, and `execute_plan` proves equality with the analyzed loop. The results count matvecs, with no claim that enumerating the family is fast.

**Theorem 3.** [Rates](Rates.lean) checks integer budgets for any t ≥ 1 with t² > log k. Set L = 1 + log(16/δ) + log t + log r + log(r+1) and require rL ≥ log k. With d = ⌈exp t⌉ and q = ⌈2 exp(t) tL⌉, the rounded widths satisfy

    m + tn ≤ 192 tL/(ε/16)² + 1 + t.

This gives the stated rate with t = ⌊√log k⌋+1 and r = t². The latter is a convenient choice for the number of sketches compared locally. The paper uses order log k / log log k, which also works with a sufficient constant for large k. More local comparisons do not add matvecs. The proof gives explicit sufficient parameters in place of unspecified large constants and unrounded loop endpoints. A singleton family needs no queries.

## Claims 3 and 4 · pages 12–13

[Sketch](Sketch.lean) now separates the tilt from the threshold in the Gaussian row argument. The earlier tilt and its bounds remain special cases. For a normalized two-column Gaussian projection and any real k ≥ 1, [Coarse](Coarse.lean) bounds the probability that the squared norm ratio is outside [1/(6k), 6k] by 0.499/k. The proof uses inequalities on energies, so zero matrices need no ratio convention. The lower and upper tails use tilts −3k and 2/5 with bounds 0.454/k and 0.045/k respectively.

**Claim 3 remains partial.** Setting k = 1/δ gives the same order with 6 in place of 2. The sharper small-ball inequality in the citation is unresolved. No failure of the claim is inferred from this difference.

**Claim 4 holds directly.** With k equal to the family size, union bounding over every residual gives one-trial failure below half, sufficient for the printed √(6k) scaling. [Amplify](Amplify.lean) checks the median of T independent trials using a product test with multipliers 1.002 and its reciprocal. The failure is at most exp(−T/10⁶). This deliberately conservative constant suffices for 2T right queries with T ≥ 10⁶ log(1/δ), rounded up. [Combined](Combined.lean) checks the residual identity for the two products and the conversion between Euclidean rows and matrix entries.

## Theorem 1 and Algorithm 4 · pages 13–14

[Grid](Grid.lean) checks three issues with the printed argument.

1. **Invalid initialization.** Take scalar A = 0 and family {1,2}. Every normalized sign sketch preserves absolute values. Line 12 always prefers the zero initializer over either candidate. Even if no candidate passes, the returned zero is outside the family. This violates membership with probability one.
2. **Untested terminal index.** The loop stops when L = R. With k = 2, ε = 1/2 and initial bound and OPT both 1, the first valid grid point is 61. Returning error 10 at every index below 61 and error 1 at 61 respects (15)–(16) with exact validation, yet every tested midpoint fails. These are admissible subroutine guarantees, not a claim about the probability of this specific transcript. The accuracy proof overlooks the surviving untested point.
3. **Threshold arithmetic.** The product (1+ε/24)(3+ε/24) exceeds 3+ε/6 by ε²/576. Thus (15)–(16) alone do not force the printed test to pass at a valid bound.

**Repair.** [Search](Search.lean) uses threshold 3+ε/5, evaluates the terminal index and returns that candidate. [Relative](Relative.lean) uses a fixed family member as fallback on a failed call. The right endpoint always passes and the lower endpoint stays at most (1+ε/12)OPT. This invariant needs no monotonicity of noisy tests. For final grid index R = ⌈log(6k)/log(1+ε/12)⌉, the trace uses at most ⌈log₂(R+1)⌉+1 calls including the final one. The hypothetical outputs on the whole grid may share randomness. A separate sign validation sketch is independent of them and uniform over all R+1 indices. Only visited calls need to run.

[EndToEnd](EndToEnd.lean) proves family membership and error at most (3+ε)OPT except for total risk δ. It bounds conditional finite failure probability by a measurable function of the Gaussian tables whose integral is at most δ. The initializer gets δ/2, validation δ/4 and each potential adaptive call δ/(4(R+1)). The comparator is any minimizer and is used only in the proof. With validation width l and internal accuracy ε/24, the resulting query count is bounded by

    2T + l + (⌈log₂(R+1)⌉+1)(m+tn).

The proof preserves the approximation factor and query rate. The printed pseudocode itself fails, so this is classified as a correction. No new counterexample to the existential approximation guarantee was found. The remaining open labels concern the lower bounds, Gaussian conditioning and extension to linear or low-complexity families.

## Claim 5 · pages 25–26

**Source proof error.** Equation (24) drops crossed pairings that have even multiplicity. For the all-ones 2 × 2 matrix, the square of a scalar sign query is 16 with probability 1/4 and zero otherwise. Its second moment is 64 and variance is 48, exceeding the claimed bound of 16. [fourth_failure](Bilinear.lean) verifies this by enumerating the two independent sign pairs. Also, a non-strict deviation threshold of zero in (25) cannot give a small failure probability for the zero residual.

**Repaired proof of the stated claim.** [bilinear_moments](Bilinear.lean) obtains the exact mean D = ‖C‖²_F and second moment at most 9D² by conditioning and bounding mixed fourth moments. [Averaging](Averaging.lean) proves variance additivity for independent samples and failure at most 1/6 at relative squared-error tolerance ε/4 for mε² ≥ 768. It handles D = 0 separately. [Median](Median.lean) constructs a median and bounds its failure by exp(−T/4) using a product test on the independent blocks. [vmv_select](VMV.lean) uses mT scalar observations of A and T ≥ 4 log(2k/δ). The same observations serve every candidate. The factor is 1+ε and success is strictly greater than 1−δ.

Run `python3 scripts/check_paper.py` from the MatrixQueries folder.
