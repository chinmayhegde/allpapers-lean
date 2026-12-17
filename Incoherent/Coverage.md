# Statement map

## Incoherent

[Signal Recovery on Incoherent Manifolds](Papers/Incoherent/README.md)

4 direct · 2 partial · 3 corrected · 0 refuted · 0 open

| Source | Status | Related Lean proof | Scope |
| --- | --- | --- | --- |
| [Theorem 1 · p. 2](https://arxiv.org/pdf/1202.1595#page=2) | partial | [Setup.precision](Papers/Incoherent/Convergence.lean#L125) · [compact_precision](Papers/Incoherent/Secants.lean#L77) | Eventual 1.5ν component accuracy for Algorithm 1 under (8). Exact projectors exist for compact models. |
| [Lemma 1 · p. 4](https://arxiv.org/pdf/1202.1595#page=4) | direct | [uniqueness](Papers/Incoherent/Main.lean#L16) | Strict lower estimate on the sum of two incoherent secants |
| [Lemma 2 · p. 5](https://arxiv.org/pdf/1202.1595#page=5) | direct | [lemma2](Papers/Incoherent/Dynamics.lean#L16) · [apart_iff](Papers/Incoherent/Secants.lean#L16) | Exact ε/(2(1−ε)) bound from normalized secant incoherence. |
| [Theorem 2 · p. 7](https://arxiv.org/pdf/1202.1595#page=7) | corrected | [Setup.stopping](Papers/Incoherent/Convergence.lean#L91) · [Example.noisy_failure](Papers/Incoherent/Counterexample.lean#L56) · [Example.time_failure](Papers/Incoherent/Counterexample.lean#L64) | Revised noise floor and logarithmic budget with γ = 0 and feasible zero start. General bound from iterate one. |
| [Theorem 3 · p. 7](https://arxiv.org/pdf/1202.1595#page=7) | corrected | [Setup.from_iterate](Papers/Incoherent/Convergence.lean#L55) · [Setup.geometric](Papers/Incoherent/Convergence.lean#L81) · [Example.noisy_failure](Papers/Incoherent/Counterexample.lean#L56) | Two inexact projectors with additive squared-distance tolerance. Revised constants and budget. |
| [Lemma 3 · p. 8](https://arxiv.org/pdf/1202.1595#page=8) | corrected | [Setup.recurrence](Papers/Incoherent/Convergence.lean#L35) · [Example.noisy_failure](Papers/Incoherent/Counterexample.lean#L56) | The noisy recurrence (9) fails. Replacement compares both measurement errors with residuals plus noise. |
| [Lemma 4 · p. 12](https://arxiv.org/pdf/1202.1595#page=12) | direct | [sparse_apart](Papers/Incoherent/Sparse.lean#L38) · [sparse_sub](Papers/Incoherent/Sparse.lean#L17) · [energy](Papers/Incoherent/Sparse.lean#L32) | Coherence bound μ(K₁+K₂) for all sparse secants of two orthonormal bases. |
| [Corollary 1 · p. 13](https://arxiv.org/pdf/1202.1595#page=13) | direct | [corollary1](Papers/Incoherent/Sparse.lean#L110) · [sparse_project](Papers/Incoherent/Sparse.lean#L63) · [identity_run](Papers/Incoherent/Sparse.lean#L87) | Convergence of both components for exact projections under (20), with a geometric rate. |
| [Corollary 2 · p. 15](https://arxiv.org/pdf/1202.1595#page=15) | partial | [manifold_bound](Papers/Incoherent/Nets.lean#L82) · [combine](Papers/Incoherent/Nets.lean#L32) · [mesh_rip](Papers/Incoherent/Random.lean#L21) | Uniform recovery under (8), component secant cover sizes and two sensing tails. Gaussian and geometric inputs remain. |
