# Fast Low-Rank Matrix Estimation without the Condition Number

[Original paper (2017)](https://arxiv.org/pdf/1712.03281) · [Lean source](Main.lean) · [Index](../../README.md)

[Statement map](../../Coverage.md#lowrank) · [Declaration index](../../Inventory.md#lowrank)

## MAPLE contraction and a stopping budget

Theorem `accuracy` combines the trajectory estimate with a logarithmic budget. The comparison lemma derives a factor of two for exact projection by the triangle inequality.

## Theorem 5, equation (3)

For projected gradients on the joint span, strong monotonicity and Lipschitz control give the squared gradient-step factor 1+M²η²−2mη. The proof propagates this through the tail map and retains the gradient at the optimum.

## Scope and limitations

The restricted gradient estimates and approximate tail bound are inputs. The sharper rank-dependent projection theorem, Hessian estimates, statistical models and their sample and time bounds remain open.

Build from the repository root with `lake build Papers.LowRank.Main`.

The SHA-256 digest of the consulted PDF is `c0c8e6065bdde2e5e5f42f08eb4e6866ce5b68f1a371cef55a95070a9fdca184`.
