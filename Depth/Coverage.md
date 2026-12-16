# Statement map

## Depth

[Implicit Sparse Regularization: The Impact of Depth and Early Stopping](Papers/Depth/README.md)

| Source | Status | Related Lean proof | Scope |
| --- | --- | --- | --- |
| [Theorem 1 · p. 4](https://arxiv.org/pdf/2108.05574#page=4) | open | — | — |
| [Corollary 1 · p. 5](https://arxiv.org/pdf/2108.05574#page=5) | open | — | — |
| [Theorem 2 · p. 6](https://arxiv.org/pdf/2108.05574#page=6) | open | — | — |
| [Proposition 1 · p. 14](https://arxiv.org/pdf/2108.05574#page=14) | open | — | — |
| [Proposition 2 · p. 15](https://arxiv.org/pdf/2108.05574#page=15) | open | — | — |
| [Lemma 1 · p. 15](https://arxiv.org/pdf/2108.05574#page=15) | direct | [gram_bounds](Papers/Depth/Bounds.lean#L10) | Normalized design to infinity norm, taking the whole support |
| [Lemma 2 · p. 15](https://arxiv.org/pdf/2108.05574#page=15) | direct | [gram_bounds](Papers/Depth/Bounds.lean#L10) | Sparse infinity norm bound from column normalization and off-diagonal coherence |
| [Lemma 3 · p. 15](https://arxiv.org/pdf/2108.05574#page=15) | partial | [lemma3](Papers/Depth/Main.lean#L118) | Maximal sub-Gaussian linear noise with specified variance proxy |
| [Theorem 3 · p. 16](https://arxiv.org/pdf/2108.05574#page=16) | open | — | — |
| [Lemma 4 · p. 18](https://arxiv.org/pdf/2108.05574#page=18) | corrected | [leak](Papers/Depth/Bounds.lean#L30), [omitted_first](Papers/Depth/Bounds.lean#L60) | First factor missing. Product from zero for the single-branch off-support recurrence, not the signed difference |
| [Lemma 5 · p. 18](https://arxiv.org/pdf/2108.05574#page=18) | direct | [lemma5](Papers/Depth/Bounds.lean#L128), [growth](Papers/Depth/Bounds.lean#L84) | Printed square-root window for the perturbed power update, deriving positivity |
| [Lemma 6 · p. 19](https://arxiv.org/pdf/2108.05574#page=19) | direct | [lemma6_below](Papers/Depth/Convergence.lean#L7), [lemma6_above](Papers/Depth/Convergence.lean#L23) | Both monotone regimes with no overshoot |
| [Lemma 7 · p. 20](https://arxiv.org/pdf/2108.05574#page=20) | direct | [lemma7](Papers/Depth/Convergence.lean#L89), [below_rate](Papers/Depth/Convergence.lean#L51), [above_rate](Papers/Depth/Convergence.lean#L68) | Both half-error times and preservation of sign |
| [Lemma 8 · p. 21](https://arxiv.org/pdf/2108.05574#page=21) | direct | [lemma8](Papers/Depth/Hitting.lean#L55), [initial_budget](Papers/Depth/Hitting.lean#L40), [progress](Papers/Depth/Hitting.lean#L8) | Midpoint hitting with discrete reciprocal progress, including the printed step bound |
| [Lemma 9 · p. 23](https://arxiv.org/pdf/2108.05574#page=23) | direct | [lemma9_near](Papers/Depth/Hitting.lean#L92), [lemma9_far](Papers/Depth/Hitting.lean#L108) | Both logarithmic rates with the initial growth time and integer transition |
| [Lemma 10 · p. 24](https://arxiv.org/pdf/2108.05574#page=24) | corrected | [lemma10](Papers/Depth/NoiseBand.lean#L67), [reversed](Papers/Depth/NoiseBand.lean#L62), [ordered](Papers/Depth/NoiseBand.lean#L7) | Exchange the two extremal targets to recover the sandwich. Printed labels fail at step one |
| [Lemma 11 · p. 25](https://arxiv.org/pdf/2108.05574#page=25) | direct | [lemma11](Papers/Depth/NoiseBand.lean#L96) | Strict progress outside the band and invariance inside at the larger step |
| [Lemma 12 · p. 25](https://arxiv.org/pdf/2108.05574#page=25) | partial | [lemma12](Papers/Depth/BandRate.lean#L98), [band_rate](Papers/Depth/BandRate.lean#L10) | Lower start uses the proof time 25/2 instead of 4 in rate units. Upper start achieves 8 |
| [Lemma 13 · p. 26](https://arxiv.org/pdf/2108.05574#page=26) | direct | [lemma13_near](Papers/Depth/BandRate.lean#L115), [lemma13_far](Papers/Depth/Overall.lean#L6) | Both noisy iteration budgets under the preceding noise and step limits |
| [Lemma 14 · p. 27](https://arxiv.org/pdf/2108.05574#page=27) | open | — | — |
| [Lemma 15 · p. 27](https://arxiv.org/pdf/2108.05574#page=27) | open | — | — |
| [Lemma 16 · p. 28](https://arxiv.org/pdf/2108.05574#page=28) | open | — | — |
| [Theorem 4 · p. 32](https://arxiv.org/pdf/2108.05574#page=32) | open | — | — |
