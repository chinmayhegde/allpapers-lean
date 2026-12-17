# Statement map

## GAN

[Solving Linear Inverse Problems Using GAN Priors: An Algorithm with Provable Guarantees](Papers/GAN/README.md)

| Source | Status | Related Lean proof | Scope |
| --- | --- | --- | --- |
| [Theorem 2.2 · p. 3](https://chinmayhegde.github.io/assets/papers/ganICASSP18.pdf#page=3) | refuted | [theorem22_refuted](Papers/GAN/Refutation.lean#L10), [zero_slack_obstruction](Papers/GAN/Boundary.lean#L65) | Original operator ordering makes the zero-slack Gaussian bound vacuous on nontrivial ranges. Gaussian refutation for any positive slack cap. A zero-slack replacement and error floors are proved in GAN/Algorithm.lean and GAN/Rate.lean. |
