# Query Efficient Structured Matrix Learning

[Original paper (2026)](https://arxiv.org/pdf/2507.19290) · [Lean source](Main.lean) · [Index](../../README.md)

[Statement map](../../Coverage.md#matrixqueries) · [Declaration index](../../Inventory.md#matrixqueries)

## Gaussian sketches and adaptive comparisons

[Sketch](Sketch.lean) bounds the Frobenius sketch error using Gaussian product samples. No independence of the different row projections is needed. Theorem `claim1` selects a member of a finite family from the sketch of the unknown matrix. A sufficient product count is $512\log(2|F|/\delta)/\varepsilon^2$. The results `survives`, `termination` and `transcript_count` treat filtering, stopping given shrinkage and adaptive transcript counts.

## Theorem 3, Algorithm 2, equations (4) and (7)–(12)

The accepted representatives satisfy a one-sided sketch bound. Comparing the minimax output with a surviving optimum gives an upper bound that contradicts the detection event for every candidate worse than (3+ε)M.

## Scope and limitations

The simple sketch uses a Gaussian distribution. The optimized adaptive query bound, probabilistic shrinkage, reuse of sketches under adaptivity, and the lower bounds remain open.

Build from the repository root with `lake build Papers.MatrixQueries.Main`.

The SHA-256 digest of the consulted PDF is `89abbfa2fb2fda847b93dba18b27c8277cb1c16fc587463ab012ea7f993ab67f`.
