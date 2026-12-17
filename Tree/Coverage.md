# Statement map

## Tree

[Nearly Linear-Time Model-Based Compressive Sensing](Papers/Tree/README.md)

7 direct · 6 partial · 2 corrected · 0 refuted · 2 open

| Source | Status | Related Lean proof | Scope |
| --- | --- | --- | --- |
| [Lemma 1 · p. 7](https://chinmayhegde.github.io/assets/papers/icalp_modelcs.pdf#page=7) | direct | [find_piece](Papers/Tree/Partition.lean#L44) · [lemma1](Papers/Tree/Partition.lean#L120) | Disjoint connected partition into at most ⌈k/α⌉ pieces of size at most dα. |
| [Theorem 1 · p. 7](https://chinmayhegde.github.io/assets/papers/icalp_modelcs.pdf#page=7) | corrected | [theorem1](Papers/Tree/Guarantees.lean#L33) · [half](Papers/Tree/Greedy.lean#L96) · [overflow](Papers/Tree/Guarantees.lean#L104) | Every exact greedy run captures at least half the optimal p-energy. Cap search width and output budget at n. |
| [Corollary 1 · p. 8](https://chinmayhegde.github.io/assets/papers/icalp_modelcs.pdf#page=8) | partial | [corollary1](Papers/Tree/Guarantees.lean#L55) · [cost_specialized](Papers/Tree/Guarantees.lean#L92) | Support and norm guarantees with capped budget and a height bound. Runtime uses abstract costs. |
| [Lemma 2 · p. 9](https://chinmayhegde.github.io/assets/papers/icalp_modelcs.pdf#page=9) | direct | [lemma2](Papers/Tree/Reconstruct.lean#L55) · [piece](Papers/Tree/Corners.lean#L16) · [corners](Papers/Tree/Corners.lean#L78) | Exact corner recursion, affine pieces and strict decrease to the threshold. |
| [Lemma 3 · p. 9](https://chinmayhegde.github.io/assets/papers/icalp_modelcs.pdf#page=9) | corrected | [leaf](Papers/Tree/Support.lean#L102) · [forced_jumps](Papers/Tree/Corners.lean#L119) · [lemma3](Papers/Tree/Main.lean#L194) · [right_constant](Papers/Tree/Main.lean#L184) | Forced size jumps at visible child breakpoints. Gain jumps there at positive prices. A leaf refutes the printed set. |
| [Theorem 5 · p. 15](https://chinmayhegde.github.io/assets/papers/icalp_modelcs.pdf#page=15) | partial | [theorem5](Papers/Tree/Sweep.lean#L106) · [stored_correct](Papers/Tree/Sweep.lean#L61) · [decreasing_rows](Papers/Tree/Rows.lean#L115) | Batched activation invariant and correct summaries. In-place ancestor update simulation remains. |
| [Theorem 2 · p. 10](https://chinmayhegde.github.io/assets/papers/icalp_modelcs.pdf#page=10) | partial | [theorem2](Papers/Tree/Rows.lean#L93) · [output](Papers/Tree/Rows.lean#L74) · [rows_exist](Papers/Tree/Rows.lean#L36) | Exact optimizer size on half-open intervals for the semantic sweep, including tied densities. |
| [Theorem 3 · p. 11](https://chinmayhegde.github.io/assets/papers/icalp_modelcs.pdf#page=11) | open | — | — |
| [Theorem 4 · p. 13](https://chinmayhegde.github.io/assets/papers/icalp_modelcs.pdf#page=13) | partial | [shape](Papers/Tree/Greedy.lean#L73) · [theorem4](Papers/Tree/Guarantees.lean#L76) | Bounds affected vertices and abstract update charges for α ≤ k. ETP and heap costs remain. |
| [Lemma 4 · p. 14](https://chinmayhegde.github.io/assets/papers/icalp_modelcs.pdf#page=14) | direct | [lemma4](Papers/Tree/Support.lean#L82) · [trace_spec](Papers/Tree/Support.lean#L37) · [Eligible.unique](Papers/Tree/Support.lean#L46) | Every eligible optimum agrees with the forced-root mask, weight and cardinality. |
| [Lemma 5 · p. 14](https://chinmayhegde.github.io/assets/papers/icalp_modelcs.pdf#page=14) | direct | [lemma5](Papers/Tree/Main.lean#L152) · [forced_score](Papers/Tree/Support.lean#L69) | Forced score agrees with clipped value through the threshold and is strictly negative above it. |
| [Lemma 6 · p. 14](https://chinmayhegde.github.io/assets/papers/icalp_modelcs.pdf#page=14) | direct | [next_price](Papers/Tree/Sweep.lean#L90) · [descendants](Papers/Tree/Sweep.lean#L22) · [ratio_at_top](Papers/Tree/Sweep.lean#L75) | Maximum inactive density attains the next threshold, with descendant coverage proved. |
| [Lemma 7 · p. 15](https://chinmayhegde.github.io/assets/papers/icalp_modelcs.pdf#page=15) | direct | [lemma7](Papers/Tree/Main.lean#L198) · [forced_score](Papers/Tree/Support.lean#L69) | Left-limit identity for the forced score at every positive price. |
| [Theorem 6 · p. 16](https://chinmayhegde.github.io/assets/papers/icalp_modelcs.pdf#page=16) | partial | [rows_length](Papers/Tree/Rows.lean#L47) · [sweep_cost](Papers/Tree/Rows.lean#L108) | Linear batch count and conditional operation bound. Heap amortization still open. |
| [Lemma 8 · p. 16](https://chinmayhegde.github.io/assets/papers/icalp_modelcs.pdf#page=16) | direct | [lemma8](Papers/Tree/Reconstruct.lean#L36) · [solve_spec](Papers/Tree/Reconstruct.lean#L18) · [findSolution](Papers/Tree/Support.lean#L93) | Linear postorder reconstruction, exact penalized optimality and interval weight and count. |
| [Theorem 7 · p. 18](https://chinmayhegde.github.io/assets/papers/icalp_modelcs.pdf#page=18) | partial | [Endpoint.missed_endpoint](Papers/Tree/Endpoint.lean#L26) · [table_scan](Papers/Tree/Rows.lean#L131) · [table_tail](Papers/Tree/Rows.lean#L143) | Corrected zero-price scan proves the stated approximation factor. Optimized runtime remains. |
| [Theorem 8 · p. 19](https://chinmayhegde.github.io/assets/papers/icalp_modelcs.pdf#page=19) | open | — | — |
