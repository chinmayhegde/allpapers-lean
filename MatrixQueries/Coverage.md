# Statement map

## MatrixQueries

[Query Efficient Structured Matrix Learning](Papers/MatrixQueries/README.md)

| Source | Status | Related Lean proof | Scope |
| --- | --- | --- | --- |
| [Theorem 1 · p. 14](https://arxiv.org/pdf/2507.19290#page=14) | open | — | — |
| [Theorem 2 · p. 17](https://arxiv.org/pdf/2507.19290#page=17) | open | — | — |
| [Corollary 1 · p. 4](https://arxiv.org/pdf/2507.19290#page=4) | open | — | — |
| [Fact 1 · p. 6](https://arxiv.org/pdf/2507.19290#page=6) | corrected | [one_column_failure](Papers/MatrixQueries/SignSketch.lean#L104), [fact1](Papers/MatrixQueries/SignSketch.lean#L94), [scaled_energy](Papers/MatrixQueries/Reuse.lean#L15) | Scaled independent signs. The printed all-δ budget fails at one column. Replacing log(1/δ) by log(4/δ) suffices. |
| [Claim 1 · p. 6](https://arxiv.org/pdf/2507.19290#page=6) | direct | [sign_select](Papers/MatrixQueries/Selection.lean#L57), [residual_eq](Papers/MatrixQueries/Selection.lean#L49) | Finite-family right-product selection with the stated rate, strict success and the sign distribution in (2). |
| [Claim 2 · p. 7](https://arxiv.org/pdf/2507.19290#page=7) | corrected | [filter_success](Papers/MatrixQueries/Filter.lean#L32), [batch](Papers/MatrixQueries/Batches.lean#L64) | Algorithm 1 with explicit integer budgets, separate failure allocations and the absolute bound even for zero OPT. |
| [Theorem 3 · p. 9](https://arxiv.org/pdf/2507.19290#page=9) | partial | [detect](Papers/MatrixQueries/Filter.lean#L70), [left_reuse](Papers/MatrixQueries/Reuse.lean#L26), [miss](Papers/MatrixQueries/Sampling.lean#L58), [shrink](Papers/MatrixQueries/Reuse.lean#L60) | Right detection, transcript-uniform left sketch, fixed-history sampling and shrinkage. Joint adaptive execution and total query guarantee remain. |
| [Claim 3 · p. 13](https://arxiv.org/pdf/2507.19290#page=13) | open | — | — |
| [Claim 4 · p. 14](https://arxiv.org/pdf/2507.19290#page=14) | open | — | — |
| [Theorem 4 · p. 16](https://arxiv.org/pdf/2507.19290#page=16) | open | — | — |
| [Lemma 1 · p. 18](https://arxiv.org/pdf/2507.19290#page=18) | open | — | — |
| [Lemma 2 · p. 18](https://arxiv.org/pdf/2507.19290#page=18) | open | — | — |
| [Corollary 2 · p. 19](https://arxiv.org/pdf/2507.19290#page=19) | open | — | — |
| [Claim 5 · p. 25](https://arxiv.org/pdf/2507.19290#page=25) | direct | [vmv_select](Papers/MatrixQueries/VMV.lean#L30), [fourth_failure](Papers/MatrixQueries/Bilinear.lean#L71), [bilinear_moments](Papers/MatrixQueries/Bilinear.lean#L55) | Scalar sign queries and a median of block means attain the claimed rate. The proof fixes the false variance bound (24). |
| [Theorem 5 · p. 26](https://arxiv.org/pdf/2507.19290#page=26) | open | — | — |
| [Lemma 3 · p. 26](https://arxiv.org/pdf/2507.19290#page=26) | open | — | — |
| [Lemma 4 · p. 27](https://arxiv.org/pdf/2507.19290#page=27) | open | — | — |
