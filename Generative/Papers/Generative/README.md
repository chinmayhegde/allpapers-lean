# Provably Convergent Algorithms for Solving Inverse Problems Using Generative Models

[Original paper (2021)](https://arxiv.org/pdf/2105.06371) · [Lean source](Main.lean) · [Index](../../README.md)

[Statement map](../../Coverage.md#generative) · [Declaration index](../../Inventory.md#generative)

## ReLU priors, phase updates and inexact PGD

A bias-free ReLU network with linear readout has a finite cover by linear spaces via [Regions](../Regions.lean). The theorem `relu_pgd` uses this count and [PGD-GAN](../GAN/Recovery.lean). The phase analysis combines a uniform local sign bound with the projected recursion. The result `myopic` gives a one-step inequality for incoherent components. [PGD](PGD.lean) contains the deterministic inexact trajectory proof.

## Theorem 2, ε-PGD

Completing the square turns a squared projection error ε into an objective penalty βε/2. Two directions of restricted strong convexity give the one-step gap factor β/α−1 and additive error (β/α−1)γΔ+βε/2.

## Scope and limitations

The ReLU argument proves that the range is closed and contains zero. [Polyhedral](../Polyhedral.lean) eliminates one variable at a time, proving that each linear image of a polyhedral cone is closed. This construction covers the bias-free network with linear readout. Arbitrary generators in the separate abstract theorems still require closedness. The phase theorem is local to a fixed oriented target, with radius $10^{-17}$ times its norm. The myopic inequality has alternative constants and explicit restricted smoothness and projection hypotheses. The full range of priors and all source rates remain open.

Build from the repository root with `lake build Papers.Generative.Main`.

The SHA-256 digest of the consulted PDF is `a128251d370ca714fd12aa89398b00454611ce702bd5b0b51e58e0f7d4123d00`.
