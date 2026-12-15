# Statement map

## Generative

[Provably Convergent Algorithms for Solving Inverse Problems Using Generative Models](Papers/Generative/README.md)

| Source | Status | Related Lean proof | Scope |
| --- | --- | --- | --- |
| [Theorem 1 · p. 6](https://arxiv.org/pdf/2105.06371#page=6) | partial | [relu_pgd](Papers/Generative/Main.lean#L63) | Gaussian recovery with proved closedness for a bias-free ReLU network |
| [Theorem 2 · p. 9](https://arxiv.org/pdf/2105.06371#page=9) | partial | [pgd_path](Papers/Generative/PGD.lean#L33) | Inexact projection trajectory with restricted inequalities |
| [Corollary 1 · p. 10](https://arxiv.org/pdf/2105.06371#page=10) | partial | [corollary1](Papers/Generative/Main.lean#L13) | Projected gradient iteration budget |
| [Theorem 3 · p. 12](https://arxiv.org/pdf/2105.06371#page=12) | partial | [phase_relu](Papers/Generative/Main.lean#L108) | Local oriented recovery for a bias-free ReLU network |
| [Theorem 4 · p. 12](https://arxiv.org/pdf/2105.06371#page=12) | partial | [phase_noise](Papers/Generative/Main.lean#L86) | Local measurement-space phase noise |
| [Theorem 5 · p. 13](https://arxiv.org/pdf/2105.06371#page=13) | partial | [myopic](Papers/Generative/Main.lean#L130) | Alternative one-step bound for incoherent components |
