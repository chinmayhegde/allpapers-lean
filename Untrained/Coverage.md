# Statement map

## Untrained

[Algorithmic Guarantees for Inverse Imaging with Untrained Network Priors](Papers/Untrained/README.md)

| Source | Status | Related Lean proof | Scope |
| --- | --- | --- | --- |
| [Lemma 1 · p. 5](https://arxiv.org/pdf/1906.08763#page=5) | partial | [decoder_rec](Papers/Untrained/Decoder.lean#L31) | Lifted two-layer linear pieces and Gaussian embedding |
| [Theorem 1 · p. 6](https://arxiv.org/pdf/1906.08763#page=6) | partial | [net_linear](Papers/Untrained/Main.lean#L67) | Uniform Gaussian reconstruction for the two-layer decoder with exact projections |
| [Theorem 2 · p. 7](https://arxiv.org/pdf/1906.08763#page=7) | partial | [net_phase](Papers/Untrained/Main.lean#L81) | Local Gaussian phase recovery, fixed oriented target and proved range closedness |
| [Corollary 1 · p. 15](https://arxiv.org/pdf/1906.08763#page=15) | partial | [cover](Papers/Untrained/Decoder.lean#L21) | Explicit count of linear pieces for two layers |
| [Corollary 2 · p. 15](https://arxiv.org/pdf/1906.08763#page=15) | refuted | [ambient_fails](Papers/Untrained/Counterexample.lean#L15) | Axis example refutes the ambient inequality |
| [Lemma 2 · p. 18](https://arxiv.org/pdf/1906.08763#page=18) | corrected | [decoder_good](Papers/Untrained/Main.lean#L47) | Measurement-space replacement for the ambient bound |
| [Lemma 3 · p. 19](https://arxiv.org/pdf/1906.08763#page=19) | partial | [ose](Papers/Embedding.lean#L126) | Arbitrary fixed Gaussian subspace |
