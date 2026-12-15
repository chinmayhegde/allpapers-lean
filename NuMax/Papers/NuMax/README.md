# NuMax: A Convex Approach for Learning Near-Isometric Linear Embeddings

[Original paper (2015)](https://chinmayhegde.github.io/assets/papers/numax_tsp.pdf) · [Lean source](Main.lean) · [Index](../../README.md)

[Statement map](../../Coverage.md#numax) · [Declaration index](../../Inventory.md#numax)

## Lemma 1 and equations (2)–(5)

Theorem `johnson_lindenstrauss` instantiates [the Gaussian family bound](../Embedding.lean) with an explicit sample budget. [Gram.lean](Gram.lean) proves the secant equivalence, convexity of each constraint and the Gram rank identity. [Trace.lean](Trace.lean) proves coercivity on the positive cone. [Optimization.lean](Optimization.lean) proves attainment by compactness and shows that an optimum vanishes on the orthogonal complement of the measured span.

## Proposition 1

[Rank.lean](Rank.lean) proves the printed ceiling bound for every optimizer, including degenerate datasets and any choice of orientations that represents all pairwise directions. Write $d$ for the dimension spanned by the point differences. Compression gives $r ≤ d$ for the optimizer rank. Select $d+1$ affinely independent points. [Directions.lean](Directions.lean) uses affine coordinates to recover the endpoints of each edge from its direction alone. Thus $r(r+1)/2 ≤ d(d+1)/2 ≤ |S|$, even after parallel directions are merged. The proof does not assume extremality.

[Realization.lean](Realization.lean) constructs a spectral square root and uses an orthonormal basis of its range. Theorem `numax` takes just a finite dataset and a nonnegative tolerance, and produces an optimum, the dimension bound and an embedding satisfying both squared-distance inequalities simultaneously. No oracle for an optimum is required.

## Scope and limitations

Both numbered claims now have proofs. The rank proof needs the full set of pairwise directions. The classification variant, numerical algorithms, convergence and costs require separate checks.

Build from the repository root with `lake build Papers.NuMax.Main`.

The SHA-256 digest of the consulted PDF is `7bc7ff56a58505698850d67c3e30a357c081f8a46d7cd218bceac9c53082697d`.
