# Model-Based Compressive Sensing

[Original paper (2010)](https://arxiv.org/pdf/0808.3572) · [Lean source](Main.lean) · [Index](../../README.md)

[Statement map](../../Coverage.md#modelcs) · [Declaration index](../../Inventory.md#modelcs)

## Gaussian RAmP, binary trees and noisy CoSaMP

[Embedding](../Embedding.lean) handles variable distortion for a finite union of subspaces. [Ramp](Ramp.lean) allows a different norm expansion $1+a_j$ at each level. With dimension at most $k$ and $P_j$ residual spaces, it suffices that the row count at every nonempty level satisfies

$$
n \ge 128 \log(2 P_j 40000^k / \varepsilon)/a_j^2.
$$

The total failure probability is at most the number of levels times $\varepsilon$. The proof includes $a_j>2$ using a separate upper tail. [Tree](Tree.lean) counts binary shapes and pairs of successive approximations. For $s\ge 1/2$ it proves norm expansion at most $j^s(1+\delta)$ with an explicit row budget independent of the maximum level, given the residual dimension bounds. [Restricted](../Restricted.lean) contains restricted adjoint, Gram, pseudoinverse and leakage estimates.

[Solver.lean](Solver.lean) finds the best one- and two-model approximations by minimizing over finite families of orthogonal projections. It constructs a restricted least-squares solution via projection onto the image, without assuming uniqueness. The recursion starts at zero and selects an admissible next iterate at every step. Ties use classical choice.

The theorem `random_cosamp` combines these steps. With failure bound $2m^4·40000^{4K}\exp(-n/10^8)$ it gives the noisy CoSaMP estimate simultaneously for every model signal, noise vector and iteration. It requires a nonempty finite family and $n>0$. It has no RIP or trajectory premise.

## Theorems 3–5 and Appendix C

[Deterministic.lean](Deterministic.lean) contains the trajectory and compressibility estimates.

A model is a family of subspaces in a finite-dimensional real inner-product space. The fourfold RIP applies to their sums. A step records the adjoint identity, best two-model head, least-squares normal equations on the merged space and best model pruning. The proof derives the contraction and equation (13) for every valid trajectory. It also proves the three-model IHT bound with rate 1/5 and noise constant 3.

## Scope and limitations

The probabilistic construction uses Gaussian entries. A general sub-Gaussian analogue is open. The tree result takes the indexed residual spaces and their dimensions as input. The compressible-signal and sorted-block results assume their respective path data.

Build from the repository root with `lake build Papers.ModelCS.Main`.

The SHA-256 digest of the consulted PDF is `475bbf105663c7a664dafbe742e70d2f4457f6289c84f9ced006b40395c7e753`.
