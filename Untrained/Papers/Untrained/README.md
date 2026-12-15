# Algorithmic Guarantees for Inverse Imaging with Untrained Network Priors

[Original paper (2019)](https://arxiv.org/pdf/1906.08763) · [Lean source](Main.lean) · [Index](../../README.md)

[Statement map](../../Coverage.md#untrained) · [Declaration index](../../Inventory.md#untrained)

## Two-layer decoder and phase retrieval

[Decoder](Decoder.lean) lifts the hidden weights to a family of linear spaces, absorbing signed output coefficients into the lifted parameters. [Regions](../Regions.lean) counts the activation patterns by shattering. [Closed](Closed.lean) absorbs absolute output coefficients into the input weights. The remaining finite sign choices give a union of closed polyhedral images. The theorem `net_linear` combines closedness, Gaussian embedding, exact projection and a logarithmic iteration budget in one uniform result. The result `net_phase` reuses one measurement draw through all steps, with an oriented initial point within $10^{-17}$ times the target norm and a step size of $1/1.01$.

**Corollary 2.** The [counterexample](Counterexample.lean) uses $A=[1\;1]$ and the first coordinate axis. All secants on the axis are measured isometrically, while $\|(I-A^\top A)e_1\|=1$. The proposed ambient bound at unit step size and distortion 0.1 would give at most 0.1. [Project](../Phase/Project.lean) controls the phase perturbation in measurement space instead.

## Scope and limitations

The exact projection is chosen mathematically. Its computational cost is open. The Gaussian phase result uses a corrected iteration analysis. No proof of the printed ambient inequality is possible from the stated restricted condition alone.

Build from the repository root with `lake build Papers.Untrained.Main`.

The SHA-256 digest of the consulted PDF is `18b361b7bdab26f1c5ab33370fc209c8e41fd3f90f5185ad4d43a3ab200e5fd5`.
