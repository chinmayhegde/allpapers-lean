# Statement map

## Neuron

[Active Learning for Single Neuron Models with Lipschitz Non-Linearities](Papers/Neuron/README.md)

| Source | Status | Related Lean proof | Scope |
| --- | --- | --- | --- |
| [Theorem 1 · p. 3](https://arxiv.org/pdf/2210.13601#page=3) | partial | [constrained_guarantee](Papers/Neuron/Main.lean#L201) | Constrained sampling algorithm with explicit constants for an isometric design |
| [Lemma 1 · p. 4](https://arxiv.org/pdf/2210.13601#page=4) | partial | [uniform](Papers/Leverage.lean#L38) | Uniform leverage sampling via a scalar net, larger dimension factor |
| [Claim 1 · p. 5](https://arxiv.org/pdf/2210.13601#page=5) | partial | [claim1](Papers/Neuron/Main.lean#L106) | Empirical comparator with factor two in the infeasible case |
| [Lemma 2 · p. 6](https://arxiv.org/pdf/2210.13601#page=6) | direct | [lemma2](Papers/Neuron/Estimation.lean#L105) | Fixed pair, sample count with constant three, leverage and Lipschitz hypotheses |
| [Lemma 3 · p. 6](https://arxiv.org/pdf/2210.13601#page=6) | partial | [lemma3](Papers/Neuron/Main.lean#L34) | One-sided nonlinear embedding on a ball for a fixed comparator |
