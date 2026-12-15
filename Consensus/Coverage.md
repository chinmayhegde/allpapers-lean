# Statement map

## Consensus

[Collaborative Deep Learning in Fixed Topology Networks](Papers/Consensus/README.md)

| Source | Status | Related Lean proof | Scope |
| --- | --- | --- | --- |
| [Lemma 1 · p. 5](https://arxiv.org/pdf/1706.07880#page=5) | partial | [expected_step](Papers/Consensus/Lyapunov.lean#L58) | Actual mixing step and Lyapunov penalty on a finite sample space. Equal successive step sizes give the fixed-step version. |
| [Lemma 2 · p. 6](https://arxiv.org/pdf/1706.07880#page=6) | partial | [lemma2](Papers/Consensus/Main.lean#L52) | Expected Lyapunov decrease with finite support, moment assumptions and explicit objective drift |
| [Proposition 1 · p. 6](https://arxiv.org/pdf/1706.07880#page=6) | partial | [agreement](Papers/Consensus/Agreement.lean#L53) | Geometric bound for distance to the stationary subspace from arbitrary starts. The contraction factor is existential. |
| [Theorem 1 · p. 6](https://arxiv.org/pdf/1706.07880#page=6) | partial | [theorem1](Papers/Consensus/Main.lean#L99) | Fixed-step rate from network updates with smoothness, PL and moment inequalities |
| [Theorem 2 · p. 7](https://arxiv.org/pdf/1706.07880#page=7) | partial | [theorem2](Papers/Consensus/Main.lean#L108) | Fixed-step gradient sum from the network update on a finite sample space |
| [Lemma 3 · p. 12](https://arxiv.org/pdf/1706.07880#page=12) | direct | [lemma3](Papers/Consensus/Objectives.lean#L26) | A global lower bound uniform in the positive step size, using continuous coercive local losses and a nonnegative mixing penalty |
| [Lemma 4 · p. 13](https://arxiv.org/pdf/1706.07880#page=13) | corrected | [lemma4](Papers/Consensus/Objectives.lean#L39) | Lipschitz bounds for sample losses yield a root-sum-square stack bound for finite sampling |
| [Proposition 2 · p. 14](https://arxiv.org/pdf/1706.07880#page=14) | partial | [agreement](Papers/Consensus/Agreement.lean#L53) | Convergence to the stationary subspace under diminishing steps for finite joint distributions |
| [Lemma 5 · p. 15](https://arxiv.org/pdf/1706.07880#page=15) | partial | [lemma5](Papers/Consensus/Mixing.lean#L73) | Vanishing expected disagreement from network updates with a uniform expected gradient bound. Each scaled term is finite. |
| [Lemma 6 · p. 15](https://arxiv.org/pdf/1706.07880#page=15) | partial | [lemma6](Papers/Consensus/Mixing.lean#L108) | Weighted disagreement summability from square-summable steps and a uniform expected gradient bound |
| [Theorem 3 · p. 16](https://arxiv.org/pdf/1706.07880#page=16) | corrected | [theorem3_variable](Papers/Consensus/Main.lean#L66) | Products of the actual factors, varying smoothness and objective drift. See no_beta in Descent.lean. |
| [Theorem 4 · p. 17](https://arxiv.org/pdf/1706.07880#page=17) | corrected | [theorem4_variable](Papers/Consensus/Main.lean#L80) | A weighted gradient sum with the change of Lyapunov penalty and step-dependent smoothness retained. |
