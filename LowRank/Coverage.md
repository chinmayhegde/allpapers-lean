# Statement map

## LowRank

[Fast Low-Rank Matrix Estimation without the Condition Number](Papers/LowRank/README.md)

| Source | Status | Related Lean proof | Scope |
| --- | --- | --- | --- |
| [Lemma 4 · p. 7](https://arxiv.org/pdf/1712.03281#page=7) | corrected | [tail_only_counterexample](Papers/LowRank/Failure.lean#L96), [spectral_bound](Papers/LowRank/Oversampling.lean#L72) | Definition 2 alone fails. The stated factor holds for aligned spectral selection with a retained versus omitted energy threshold. |
| [Theorem 5 · p. 7](https://arxiv.org/pdf/1712.03281#page=7) | partial | [spectral_step](Papers/LowRank/Descent.lean#L108), [interval_failure](Papers/LowRank/Rates.lean#L13), [contract_rank](Papers/LowRank/Rates.lean#L37) | Equation (3) with spectral selection and joint curvature. The printed interval fails. General approximate singular vectors remain unresolved. |
| [Theorem 6 · p. 10](https://arxiv.org/pdf/1712.03281#page=10) | partial | [sensing_score](Papers/LowRank/Scores.lean#L57) | Equation (5) for the gradient of (4) on the upper RIP event. Random design probability remains. |
| [Corollary 7 · p. 10](https://arxiv.org/pdf/1712.03281#page=10) | partial | [sensing_budget](Papers/LowRank/Scores.lean#L93) | Equation (6) from zero with varying projected scores and explicit budget, conditional on descent and upper RIP. |
| [Theorem 8 · p. 10](https://arxiv.org/pdf/1712.03281#page=10) | partial | [sensing_curvature](Papers/LowRank/Curvature.lean#L58) | Both stated curvature constants for (4) from link derivative bounds and two-sided RIP. No random design theorem. |
| [Theorem 9 · p. 13](https://arxiv.org/pdf/1712.03281#page=13) | corrected | [positive_step](Papers/LowRank/Rates.lean#L59), [interval_failure](Papers/LowRank/Rates.lean#L13) | PSD projection, exact joint noise and strict contraction with a corrected step and explicit oversampling under joint-space curvature. |
| [Theorem 10 · p. 13](https://arxiv.org/pdf/1712.03281#page=13) | partial | [covariance_score](Papers/LowRank/Scores.lean#L29) | Equation (10) with constant √3 times the spectral constant, conditional on the covariance event in Lemma 16. |
| [Theorem 11 · p. 13](https://arxiv.org/pdf/1712.03281#page=13) | open | — | — |
| [Theorem 12 · p. 14](https://arxiv.org/pdf/1712.03281#page=14) | open | — | — |
| [Theorem 13 · p. 14](https://arxiv.org/pdf/1712.03281#page=14) | open | — | — |
| [Lemma 15 · p. 24](https://arxiv.org/pdf/1712.03281#page=24) | direct | [exact_truncation](Papers/LowRank/Oversampling.lean#L110) | Equation (17) in right singular coordinates for arbitrary target column space, including rank zero. |
| [Lemma 16 · p. 28](https://arxiv.org/pdf/1712.03281#page=28) | open | — | — |
| [Lemma 17 · p. 28](https://arxiv.org/pdf/1712.03281#page=28) | open | — | — |
| [Lemma 18 · p. 28](https://arxiv.org/pdf/1712.03281#page=28) | direct | [weyl](Papers/LowRank/Weyl.lean#L88) | Pointwise singular value perturbation in operator norm for arbitrary ordered singular systems. |
