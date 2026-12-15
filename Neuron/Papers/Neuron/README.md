# Active Learning for Single Neuron Models with Lipschitz Non-Linearities

[Original paper (2023)](https://arxiv.org/pdf/2210.13601) · [Lean source](Main.lean) · [Index](../../README.md)

[Statement map](../../Coverage.md#neuron) · [Declaration index](../../Inventory.md#neuron)

## Constrained and regularized active learning

[Estimation](Estimation.lean) proves Lemma 2 with $m\ge 3d\log(2/\delta)/\varepsilon^2$. [Sampling](../Sampling.lean) constructs the finite iid product weights, proves normalization, a Bernstein bound and Markov comparison. The input is an isometric design with a leverage envelope and a link of Lipschitz constant at most one in scaled coordinates.

In [Main](Main.lean), `lemma3` covers the parameter ball while allowing the comparator to lie outside it. The result `constrained_guarantee` constructs a sampled constrained optimizer for Algorithm 1. For any comparator $u$ the loss is at most $40002\mathrm{OPT}_u+8034\varepsilon\|u\|^2$ except on mass below $1/10$. The fit is chosen before the response and sees only the sampled labels. The two sample inequalities give order $d^2\log(2/\varepsilon)/\varepsilon^4$ when the leverage parameter equals the dimension.

An alternative regularized learner, `guarantee`, uses order $d^2\log(2/\varepsilon)/\varepsilon^2$ and gives $46004\mathrm{OPT}_u+\varepsilon\|u\|^2$ at the same confidence. Both estimators use classical minimizers.

## Scope and limitations

The reduction from an arbitrary design to isometric coordinates, construction of the leverage distribution and the sharp matrix Chernoff sample bound in the background lemma remain open. The estimates count sampled labels. They give no computational bound on nonconvex minimization.

Build from the repository root with `lake build Papers.Neuron.Main`.

The SHA-256 digest of the consulted PDF is `aed251b380f46cd21c450a458b3214a9d7d993e4542b035ff57b27ce08989ae7`.
