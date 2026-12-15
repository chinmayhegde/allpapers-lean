# Fast, Sample-Efficient Algorithms for Structured Phase Retrieval

[Original paper (2017)](https://chinmayhegde.github.io/assets/papers/fastphaseNIPS.pdf) · [Lean source](Main.lean) · [Index](../../README.md)

[Statement map](../../Coverage.md#structuredphase) · [Declaration index](../../Inventory.md#structuredphase)

## A Gaussian CoSaMP step with phase correction

Theorem `gaussian_step` controls an update with signs recomputed from a nearby iterate. It uses the sign-error event from [Phase](../Phase/Local.lean) and the model CoSaMP contraction. The theorem `outer` handles a supplied sequence of per-step inequalities.

## Theorems 3.2 and 4.2, warm-started inner solve

Treat signed magnitudes as linear observations with phase noise. The model-based CoSaMP contraction yields a coefficient 2⁻ᵏ+15ρ after k inner iterations from the previous outer iterate, for a phase error bounded by ρ times the current error.

## Scope and limitations

The local theorem is for a fixed target in a finite union of subspaces. Its explicit radius is $10^{-17}$ times the signal norm. Spectral initialization and the full multi-stage structured algorithms are open.

Build from the repository root with `lake build Papers.StructuredPhase.Main`.

The SHA-256 digest of the consulted PDF is `01c6b69a38dc07603accd2a74748465c3cdfea687300a598db8b27d9c9856f2b`.
