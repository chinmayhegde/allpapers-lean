# Statement map

## Graph

[A Nearly-Linear Time Framework for Graph-Structured Sparsity](Papers/Graph/README.md)

| Source | Status | Related Lean proof | Scope |
| --- | --- | --- | --- |
| [Theorem 3 · p. 3](https://chinmayhegde.github.io/assets/papers/clusters_icml.pdf#page=3) | partial | [iid_recovery](Papers/Graph/Growth/IID.lean#L119) | Gaussian product law and explicit threshold |
| [Theorem 5 · p. 5](https://chinmayhegde.github.io/assets/papers/clusters_icml.pdf#page=5) | partial | [theorem5](Papers/Graph/Growth/Recovery.lean#L63) | Finite edge list and any legal growth run |
| [Theorem 6 · p. 6](https://chinmayhegde.github.io/assets/papers/clusters_icml.pdf#page=6) | partial | [grid_event](Papers/Graph/Growth/Grid.lean#L36) | Integer ticks from synchronized clocks |
| [Theorem 7 · p. 6](https://chinmayhegde.github.io/assets/papers/clusters_icml.pdf#page=6) | partial | [repaired28](Papers/Graph/Growth/Complexity.lean#L117) | Modified rule and cost assumptions |
| [Theorem 8 · p. 6](https://chinmayhegde.github.io/assets/papers/clusters_icml.pdf#page=6) | partial | [tail_search_correct](Papers/Graph/Search.lean#L169) | Normalized, fixed parameters |
| [Theorem 9 · p. 6](https://chinmayhegde.github.io/assets/papers/clusters_icml.pdf#page=6) | partial | [theorem9](Papers/Graph/Forest.lean#L134) | Fixed parameters and PCSF interface |
| [Lemma 10 · p. 7](https://chinmayhegde.github.io/assets/papers/clusters_icml.pdf#page=7) | partial | [lemma10](Papers/Graph/Tour.lean#L115) | Existence for doubled walks |
| [Theorem 11 · p. 7](https://chinmayhegde.github.io/assets/papers/clusters_icml.pdf#page=7) | corrected | [corrected11](Papers/Graph/Tour.lean#L235) | Corrected budget and pruning. Path.lean shows why exact output cardinality can fail. |
| [Theorem 12 · p. 7](https://chinmayhegde.github.io/assets/papers/clusters_icml.pdf#page=7) | corrected | [total](Papers/Graph/Growth/Total.lean#L79) | Corrected recovery plus priced searches. Path.lean proves failure of the printed hypothesis even with positive noise. |
| [Theorem 13 · p. 7](https://chinmayhegde.github.io/assets/papers/clusters_icml.pdf#page=7) | partial | [theorem13](Papers/Graph/Coding.lean#L159) | Alternative finite count |
| [Lemma 14 · p. 14](https://chinmayhegde.github.io/assets/papers/clusters_icml.pdf#page=14) | partial | [lemma14](Papers/Graph/Search.lean#L152) | Normalized zero exit |
| [Theorem 15 · p. 15](https://chinmayhegde.github.io/assets/papers/clusters_icml.pdf#page=15) | partial | [search_time](Papers/Graph/Growth/Invoice.lean#L53) | Actual queries, grid and prize conditions |
| [Lemma 16 · p. 18](https://chinmayhegde.github.io/assets/papers/clusters_icml.pdf#page=18) | partial | [lemma16](Papers/Graph/Tour.lean#L148) | Proportional allocation |
| [Theorem 17 · p. 19](https://chinmayhegde.github.io/assets/papers/clusters_icml.pdf#page=19) | partial | [head_search_correct](Papers/Graph/Search.lean#L88) | Corrected, fixed accuracy |
| [Theorem 18 · p. 20](https://chinmayhegde.github.io/assets/papers/clusters_icml.pdf#page=20) | partial | [search_time](Papers/Graph/Growth/Invoice.lean#L53) | Actual queries, grid and prize conditions |
| [Lemma 21 · p. 23](https://chinmayhegde.github.io/assets/papers/clusters_icml.pdf#page=23) | partial | [lemma21](Papers/Graph/Dual.lean#L18) | Degree accounting |
| [Lemma 22 · p. 23](https://chinmayhegde.github.io/assets/papers/clusters_icml.pdf#page=23) | partial | [lemma22](Papers/Graph/Dual.lean#L59) | Contraction interface |
| [Lemma 23 · p. 24](https://chinmayhegde.github.io/assets/papers/clusters_icml.pdf#page=24) | partial | [lemma23](Papers/Graph/Dual.lean#L89) | Accumulated credit inequality |
| [Lemma 24 · p. 24](https://chinmayhegde.github.io/assets/papers/clusters_icml.pdf#page=24) | partial | [lower](Papers/Graph/Cuts.lean#L107) | Edge comparison by forest induction |
| [Theorem 25 · p. 25](https://chinmayhegde.github.io/assets/papers/clusters_icml.pdf#page=25) | partial | [correctness](Papers/Graph/Growth/Algorithm.lean#L58) | Alternative recursive growth proof |
| [Theorem 26 · p. 28](https://chinmayhegde.github.io/assets/papers/clusters_icml.pdf#page=28) | partial | [grid_event](Papers/Graph/Growth/Grid.lean#L36) | Integer clock representation |
| [Corollary 27 · p. 30](https://chinmayhegde.github.io/assets/papers/clusters_icml.pdf#page=30) | corrected | [repaired27](Papers/Graph/Growth/Complexity.lean#L90) | Repaired event count, original rule fails |
| [Theorem 28 · p. 30](https://chinmayhegde.github.io/assets/papers/clusters_icml.pdf#page=30) | corrected | [repaired28](Papers/Graph/Growth/Complexity.lean#L117) | Repaired per-level cost model |
