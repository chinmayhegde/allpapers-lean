# Phase Retrieval for Signals in Unions of Subspaces

[Original paper (2018)](https://arxiv.org/pdf/1807.06222) · [Lean source](Main.lean) · [Index](../../README.md)

[Statement map](../../Coverage.md#unionphase) · [Declaration index](../../Inventory.md#unionphase)

## Local Gaussian phase retrieval with sign alignment

For a fixed target in a nonempty finite family of subspaces, `fit` constructs a least squares minimizer. The estimate includes both orientations of the target. A single random draw works simultaneously for every initialization in the indicated basin and every iteration. The theorem `theorem41` controls the failure probability. The proof uses [the sign event](../Phase/Local.lean), [moment bounds](../Phase/Moment.lean) and [the shared iteration argument](../Phase/Iteration.lean).

## Scope and limitations

The Gaussian result requires initial distance up to sign at most $10^{-17}$ times the target norm. The result is local. It does not construct a spectral initializer or establish the paper’s full range of constants.

Build from the repository root with `lake build Papers.UnionPhase.Main`.

The SHA-256 digest of the consulted PDF is `ae15a3136a7ff24adbd949a083713526f9a1c091c22bb5485213147faaf28c7c`.
