# Nearly Linear-Time Model-Based Compressive Sensing

[Original paper (2014)](https://chinmayhegde.github.io/assets/papers/icalp_modelcs.pdf) · [Lean source](Main.lean) · [Index](../../README.md)

[Statement map](../../Coverage.md#tree) · [Declaration index](../../Inventory.md#tree)

## Price thresholds, ties and the density rule

The value function is continuous and convex. Strict decrease of the raw penalized score gives a unique crossing. The chosen forest is constant on intervals with no new threshold, including the right side of a tie. Lemmas 5–7 use these properties to justify selection of the next threshold by density.

## Appendix B.1, Lemma 4 and the Pareto recurrence

An ordered forest uses first-child and next-sibling links. A feasible selection cannot keep a node below a deleted parent. The dynamic program maximizes weight minus price times size. The proof constructs an attaining selection and shows that increasing price reduces optimal size and weight weakly.

## Scope and limitations

The model allows the empty forest. The density proof assumes the indexed nodes include the relevant descendant breakpoints. The full FindPareto program, runtime analysis and the head and tail approximation guarantees remain open.

Build from the repository root with `lake build Papers.Tree.Main`.

The SHA-256 digest of the consulted PDF is `460f12ae3c42e49cff1b8adf4bdf026e2b5accb30659b0af1554614d63479e8d`.
