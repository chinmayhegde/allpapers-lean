# Statement map

## Kaczmarz

[A Kaczmarz Algorithm for Solving Tree Based Distributed Systems of Equations](Papers/Kaczmarz/README.md)

| Source | Status | Related Lean proof | Scope |
| --- | --- | --- | --- |
| [Theorem 14 · p. 13](https://arxiv.org/pdf/1904.05732#page=13) | partial | [theorem14](Papers/Kaczmarz/Main.lean#L168) | Limit as relaxation decreases to zero and weighted minimum |
| [Lemma 1 · p. 6](https://arxiv.org/pdf/1904.05732#page=6) | direct | [lemma1](Papers/Kaczmarz/Tree.lean#L60) | Recursive pooling on the tree equals the weighted sum over leaves. The path products sum to one. |
| [Theorem 2 · p. 6](https://arxiv.org/pdf/1904.05732#page=6) | direct | [theorem2](Papers/Kaczmarz/Network.lean#L74) | One-step geometric bound for the full tree with a unique solution. Convergence follows from theorem4. |
| [Lemma 3 · p. 7](https://arxiv.org/pdf/1904.05732#page=7) | direct | [lemma3](Papers/Kaczmarz/RowFormula.lean#L50) | Pathwise and recursively pooled affine updates for an arbitrary right-hand side. No consistency assumption. |
| [Theorem 4 · p. 8](https://arxiv.org/pdf/1904.05732#page=8) | direct | [theorem4](Papers/Kaczmarz/Consistent.lean#L56) | Minimum-norm limit from the orthogonal complement of the common nullspace. See row_formula and equations. |
| [Lemma 5 · p. 8](https://arxiv.org/pdf/1904.05732#page=8) | corrected | [lemma5_closure](Papers/Kaczmarz/Hilbert.lean#L38) | Hilbert-space version with closure of the range. The unmodified finite-dimensional version is lemma5. |
| [Lemma 6 · p. 8](https://arxiv.org/pdf/1904.05732#page=8) | direct | [lemma6](Papers/Kaczmarz/Pool.lean#L34) | Near-preservation for a relaxed product in real or complex finite dimension |
| [Lemma 7 · p. 8](https://arxiv.org/pdf/1904.05732#page=8) | direct | [lemma7](Papers/Kaczmarz/Pool.lean#L82) | Near-preservation for a finite convex combination of relaxed products |
| [Lemma 8 · p. 8](https://arxiv.org/pdf/1904.05732#page=8) | direct | [lemma8](Papers/Kaczmarz/Pool.lean#L75) | The fixed vectors are precisely those in the kernel of every row projection. |
| [Lemma 9 · p. 9](https://arxiv.org/pdf/1904.05732#page=9) | direct | [lemma9](Papers/Kaczmarz/Powers.lean#L70) | Strong convergence of powers to the common nullspace projection |
| [Lemma 10 · p. 12](https://arxiv.org/pdf/1904.05732#page=12) | direct | [lemma10](Papers/Kaczmarz/Hilbert.lean#L94) | Path nonexpansion and rigidity of eigenvalues of modulus one. Pool.lean proves lemma10_pool. |
| [Theorem 11 · p. 12](https://arxiv.org/pdf/1904.05732#page=12) | direct | [theorem11](Papers/Kaczmarz/Powers.lean#L95) | Spectral radius strictly below one on the orthogonal complement of the common nullspace |
| [Corollary 12 · p. 13](https://arxiv.org/pdf/1904.05732#page=13) | partial | [corollary12](Papers/Kaczmarz/Consistent.lean#L16) | Affine recursion with linear rate on the row space given a translation in that space |
| [Lemma 13 · p. 13](https://arxiv.org/pdf/1904.05732#page=13) | partial | [update_eq](Papers/Kaczmarz/LeastSquares.lean#L77) | Residual identity for the alternative normal equation |
| [Corollary 15 · p. 14](https://arxiv.org/pdf/1904.05732#page=14) | partial | [node_limit](Papers/Kaczmarz/Main.lean#L241) | Continuity of a finite row path |
| [Corollary 16 · p. 14](https://arxiv.org/pdf/1904.05732#page=14) | partial | [pool_limit](Papers/Kaczmarz/Main.lean#L247) | Continuity of a finite weighted average |
| [Lemma 17 · p. 15](https://arxiv.org/pdf/1904.05732#page=15) | direct | [lemma17](Papers/Kaczmarz/Propagation.lean#L51) | Exact propagation in path order and the bound 2 times depth times the node error cap |
| [Theorem 18 · p. 16](https://arxiv.org/pdf/1904.05732#page=16) | refuted | [theorem18_refuted](Papers/Kaczmarz/Instability.lean#L175) | A 20-node noise example has spectral radius zero and limsup 42.5 above 40. Network.lean proves corrected18 with a norm factor. |
