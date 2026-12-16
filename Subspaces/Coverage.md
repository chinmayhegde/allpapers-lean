# Statement map

## Subspaces

[Fast Recovery from a Union of Subspaces](Papers/Subspaces/README.md)

| Source | Status | Related Lean proof | Scope |
| --- | --- | --- | --- |
| [Theorem 5 · p. 4](https://chinmayhegde.github.io/assets/papers/structured_subspaces.pdf#page=4) | partial | [single_model_recovery](Papers/Subspaces/Recovery.lean#L133), [work](Papers/Subspaces/Recovery.lean#L177) | Constant-fold output models of p. 16 with boosted sum size, known positive noise and signal budget |
| [Theorem 6 · p. 5](https://chinmayhegde.github.io/assets/papers/structured_subspaces.pdf#page=5) | partial | [application](Papers/Subspaces/LowRank.lean#L90), [printed_rate](Papers/Subspaces/LowRank.lean#L72) | Corrected contraction parameters conditional on uniform projections and joint RIP. Rank instantiation and runtime remain |
| [Theorem 7 · p. 6](https://chinmayhegde.github.io/assets/papers/structured_subspaces.pdf#page=6) | partial | [hierarchical_tail](Papers/Subspaces/Histogram.lean#L220) | Norm factor 1+ε for hierarchical comparators. Oracle implementation and tiling reduction remain |
| [Theorem 8 · p. 6](https://chinmayhegde.github.io/assets/papers/structured_subspaces.pdf#page=6) | open | — | — |
| [Lemma 13 · p. 13](https://chinmayhegde.github.io/assets/papers/structured_subspaces.pdf#page=13) | corrected | [missed_component](Papers/Subspaces/Iteration.lean#L73), [negative_capture](Papers/Subspaces/Counterexamples.lean#L19) | Derives (8) and proxy comparison with 0 ≤ η₀ < 1. The upper restriction alone fails |
| [Theorem 9 · p. 8](https://chinmayhegde.github.io/assets/papers/structured_subspaces.pdf#page=8) | corrected | [step](Papers/Subspaces/Iteration.lean#L106), [negative_capture](Papers/Subspaces/Counterexamples.lean#L19) | Algorithm 1 from model RIP and pointwise oracles, requiring 0 ≤ η₀ < 1 |
| [Theorem 10 · p. 9](https://chinmayhegde.github.io/assets/papers/structured_subspaces.pdf#page=9) | direct | [arbitrary_head](Papers/Subspaces/Recovery.lean#L185), [internal_model](Papers/Subspaces/Models.lean#L167) | Algorithm 2 with explicit depth, output sum model and exact call and merge counts |
| [Fact 11 · p. 9](https://chinmayhegde.github.io/assets/papers/structured_subspaces.pdf#page=9) | open | — | — |
| [Lemma 12 · p. 13](https://chinmayhegde.github.io/assets/papers/structured_subspaces.pdf#page=13) | corrected | [projected_bounds](Papers/Subspaces/Iteration.lean#L124), [ambient_failure](Papers/Subspaces/Iteration.lean#L145) | (5) and (6) plus the ambient repair of (7) replacing I with the projector |
| [Claim 14 · p. 14](https://chinmayhegde.github.io/assets/papers/structured_subspaces.pdf#page=14) | corrected | [tangent](Papers/Subspaces/Iteration.lean#L23), [negative_z](Papers/Subspaces/Counterexamples.lean#L9) | Requires z ≥ 0 and 0 ≤ η₀ < 1. Allows negative η₀z−w |
| [Corollary 15 · p. 15](https://chinmayhegde.github.io/assets/papers/structured_subspaces.pdf#page=15) | direct | [corollary15](Papers/Subspaces/Recovery.lean#L158), [positive_capture](Papers/Subspaces/Recovery.lean#L144) | Ceiling budget and (17) on their defined domain. Contraction forces positive capture |
| [Theorem 16 · p. 17](https://chinmayhegde.github.io/assets/papers/structured_subspaces.pdf#page=17) | corrected | [recursive_boost](Papers/Subspaces/Models.lean#L137), [two_lines](Papers/Subspaces/Counterexamples.lean#L59) | Norm ratio a√(1+(1−a)²) after one merge. The printed ratio fails on 81 coordinate lines |
| [Theorem 17 · p. 19](https://chinmayhegde.github.io/assets/papers/structured_subspaces.pdf#page=19) | partial | [repeated_recovery](Papers/Subspaces/Recovery.lean#L122), [work](Papers/Subspaces/Recovery.lean#L177) | Repeated joint-model RIP, explicit constants and update counts for the supplied positive-noise budget |
| [Theorem 18 · p. 20](https://chinmayhegde.github.io/assets/papers/structured_subspaces.pdf#page=20) | partial | [svd_transfer](Papers/Subspaces/LowRank.lean#L48), [captured_energy](Papers/Subspaces/LowRank.lean#L34) | Column projections and both estimates on the Fact 11 event given spectral optimality. Sampling and runtime remain |
| [Lemma 20 · p. 23](https://chinmayhegde.github.io/assets/papers/structured_subspaces.pdf#page=23) | direct | [oracle_duality](Papers/Subspaces/Histogram.lean#L21) | (24) implies (25) against every competitor for arbitrary real penalties |
| [Lemma 21 · p. 24](https://chinmayhegde.github.io/assets/papers/structured_subspaces.pdf#page=24) | direct | [histogram_gap](Papers/Subspaces/Histogram.lean#L74), [spacing_spec](Papers/Subspaces/Histogram.lean#L51) | All block partitions, including hierarchical ones. Minimum nonzero absolute separation |
| [Lemma 22 · p. 24](https://chinmayhegde.github.io/assets/papers/structured_subspaces.pdf#page=24) | direct | [exact_fit](Papers/Subspaces/Histogram.lean#L96), [histogram_gap](Papers/Subspaces/Histogram.lean#L74) | Exact membership and piece bound at ε_min/(2k) for positive k |
| [Theorem 23 · p. 25](https://chinmayhegde.github.io/assets/papers/structured_subspaces.pdf#page=25) | corrected | [tail_search](Papers/Subspaces/Histogram.lean#L188), [endpoint_failure](Papers/Subspaces/Histogram.lean#L243) | Squared-error endpoint and bounded bisection with explicit logarithmic oracle budget |
| [Lemma 24 · p. 27](https://chinmayhegde.github.io/assets/papers/structured_subspaces.pdf#page=27) | corrected | [cyclic_window](Papers/Subspaces/Windows.lean#L53), [star_failure](Papers/Subspaces/Windows.lean#L90) | Nonnegative weights and a padded cyclic tour. A linear first-visit window can fail |
| [Lemma 25 · p. 29](https://chinmayhegde.github.io/assets/papers/structured_subspaces.pdf#page=29) | open | — | — |
| [Theorem 26 · p. 30](https://chinmayhegde.github.io/assets/papers/structured_subspaces.pdf#page=30) | open | — | — |
| [Theorem 27 · p. 33](https://chinmayhegde.github.io/assets/papers/structured_subspaces.pdf#page=33) | open | — | — |
| [Theorem 28 · p. 33](https://chinmayhegde.github.io/assets/papers/structured_subspaces.pdf#page=33) | open | — | — |
