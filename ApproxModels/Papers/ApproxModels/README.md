# Approximation Algorithms for Model-Based Compressive Sensing

[Original paper (2015)](https://arxiv.org/pdf/1406.1579) · [Lean source](Main.lean) · [Index](../../README.md)

[Statement map](../../Coverage.md#approxmodels) · [Declaration index](../../Inventory.md#approxmodels)

## AM-IHT, AM-CoSaMP and head amplification

Theorem `projected_iht` obtains the proxy bounds from joint RIP. Theorem `am_cosamp` uses the same estimates with a least squares comparison and arbitrary head and tail constants. Corollary 12 gives a logarithmic iteration budget. Theorem 18 amplifies a head guarantee by repeated residual selection for nonnegative weights.

## Lemma 10 and Theorem 11

The proxy estimate follows from restricted isometry, the adjoint equation and orthogonal projection. A two-dimensional Cauchy inequality bounds the missed component without the extra noise term in equation (9). The IHT step combines two proxy bounds, head capture, orthogonality and tail approximation.

## Scope and limitations

The approximation oracles are hypotheses. The RIP-1 and expander results, the constrained earth mover model, integral flows and the full running time still require proofs.

Build from the repository root with `lake build Papers.ApproxModels.Main`.

The SHA-256 digest of the consulted PDF is `756ced6d3c10a7af66052dcbec87302a41997733e39ec38d9f202313be452942`.
