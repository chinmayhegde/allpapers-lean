# Statement map

## MatrixQueries

[Query Efficient Structured Matrix Learning](Papers/MatrixQueries/README.md)

| Source | Status | Related Lean proof | Scope |
| --- | --- | --- | --- |
| [Theorem 1 · p. 14](https://arxiv.org/pdf/2507.19290#page=14) | corrected | [outsider](Papers/MatrixQueries/Grid.lean#L15), [terminal_gap](Papers/MatrixQueries/Grid.lean#L37), [threshold_gap](Papers/MatrixQueries/Grid.lean#L32), [reduction](Papers/MatrixQueries/Search.lean#L30), [theorem1](Papers/MatrixQueries/EndToEnd.lean#L15) | Zero can win outside the family. Check the final endpoint and raise the test to 3+ε/5. End-to-end (3+ε)OPT guarantee with total risk δ |
| [Theorem 2 · p. 17](https://arxiv.org/pdf/2507.19290#page=17) | open | — | — |
| [Corollary 1 · p. 4](https://arxiv.org/pdf/2507.19290#page=4) | open | — | — |
| [Fact 1 · p. 6](https://arxiv.org/pdf/2507.19290#page=6) | corrected | [one_column_failure](Papers/MatrixQueries/SignSketch.lean#L104), [fact1](Papers/MatrixQueries/SignSketch.lean#L94), [scaled_energy](Papers/MatrixQueries/Reuse.lean#L15) | Scaled independent signs. The printed all-δ budget fails at one column. Replacing log(1/δ) by log(4/δ) suffices. |
| [Claim 1 · p. 6](https://arxiv.org/pdf/2507.19290#page=6) | direct | [sign_select](Papers/MatrixQueries/Selection.lean#L57), [residual_eq](Papers/MatrixQueries/Selection.lean#L49) | Finite-family right-product selection with the stated rate, strict success and the sign distribution in (2). |
| [Claim 2 · p. 7](https://arxiv.org/pdf/2507.19290#page=7) | corrected | [filter_success](Papers/MatrixQueries/Filter.lean#L32), [batch](Papers/MatrixQueries/Batches.lean#L64) | Algorithm 1 with explicit integer budgets, separate failure allocations and the absolute bound even for zero OPT. |
| [Theorem 3 · p. 9](https://arxiv.org/pdf/2507.19290#page=9) | direct | [theorem3](Papers/MatrixQueries/Loop.lean#L82), [execute_plan](Papers/MatrixQueries/Queries.lean#L88), [budget](Papers/MatrixQueries/Budget.lean#L42), [optimized](Papers/MatrixQueries/Rates.lean#L34) | Full adaptive execution, shared left sketch, uniform subsets without replacement and minimax return. Explicit rounded widths give the stated query rate |
| [Claim 3 · p. 13](https://arxiv.org/pdf/2507.19290#page=13) | partial | [coarse](Papers/MatrixQueries/Coarse.lean#L45), [tails](Papers/MatrixQueries/Coarse.lean#L19) | Two Gaussian columns. Squared ratios between δ/6 and 6/δ with failure at most 0.499δ. Sharper factor 2 remains |
| [Claim 4 · p. 14](https://arxiv.org/pdf/2507.19290#page=14) | direct | [single](Papers/MatrixQueries/Coarse.lean#L63), [claim4](Papers/MatrixQueries/Amplify.lean#L86), [coarse_access](Papers/MatrixQueries/Combined.lean#L20) | Median of independent two-column Gaussian trials, printed √(6k) scaling and 6k OPT guarantee with logarithmic query count |
| [Theorem 4 · p. 16](https://arxiv.org/pdf/2507.19290#page=16) | open | — | — |
| [Lemma 1 · p. 18](https://arxiv.org/pdf/2507.19290#page=18) | open | — | — |
| [Lemma 2 · p. 18](https://arxiv.org/pdf/2507.19290#page=18) | open | — | — |
| [Corollary 2 · p. 19](https://arxiv.org/pdf/2507.19290#page=19) | open | — | — |
| [Claim 5 · p. 25](https://arxiv.org/pdf/2507.19290#page=25) | direct | [vmv_select](Papers/MatrixQueries/VMV.lean#L30), [fourth_failure](Papers/MatrixQueries/Bilinear.lean#L71), [bilinear_moments](Papers/MatrixQueries/Bilinear.lean#L55) | Scalar sign queries and a median of block means attain the claimed rate. The proof fixes the false variance bound (24). |
| [Theorem 5 · p. 26](https://arxiv.org/pdf/2507.19290#page=26) | open | — | — |
| [Lemma 3 · p. 26](https://arxiv.org/pdf/2507.19290#page=26) | open | — | — |
| [Lemma 4 · p. 27](https://arxiv.org/pdf/2507.19290#page=27) | open | — | — |
