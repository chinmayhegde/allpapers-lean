# Implicit Sparse Regularization: The Impact of Depth and Early Stopping

[Original paper (2021)](https://arxiv.org/pdf/2108.05574) · [Lean source](Main.lean) · [Index](../../README.md)

[Statement map](../../Coverage.md#depth) · [Declaration index](../../Inventory.md#depth)

## Coherence, noise and early stopping

Lemma 1 gives the row estimate from entry bounds. Lemma 3 uses [Noise](../Noise.lean) to derive simultaneous coordinate tails for independent sub-Gaussian noise and normalized columns. The parameter in the moment generating function is a variance proxy. The deterministic proof also includes a noisy growth window and an off-support estimate.

## Appendix A.3, Lemma 2 and the growth argument of Lemma 5

The normalized Gram error on any row is at most kμR for a k-sparse vector of coordinate bound R. A separate potential argument for a positive latent coordinate u bounds its growth under u′ ≤ u(1+B uᵏ). The early stopping window follows by induction.

## Scope and limitations

The full coupled positive and negative iterates, support induction, transition times and final statistical estimation guarantees remain open.

Build from the repository root with `lake build Papers.Depth.Main`.

The SHA-256 digest of the consulted PDF is `5f92f3e3cbfbdfd1bf6d2b2d587af9c7eb3d9550d38dcec342dfcac6311a0c70`.
