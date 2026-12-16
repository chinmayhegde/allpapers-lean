# Statement map

## Attention

[On The Computational Complexity of Self-Attention](Papers/Attention/README.md)

| Source | Status | Related Lean proof | Scope |
| --- | --- | --- | --- |
| [Lemma 1 · p. 4](https://arxiv.org/pdf/2209.04881#page=4) | partial | [tvpp](Papers/Attention/Main.lean#L233) | Orthogonality to threshold dot product |
| [Lemma 2 · p. 4](https://arxiv.org/pdf/2209.04881#page=4) | partial | [bhf](Papers/Attention/Main.lean#L246) | Orthogonality to Hamming far pair |
| [Lemma 3 · p. 5](https://arxiv.org/pdf/2209.04881#page=5) | partial | [bhc](Papers/Attention/Main.lean#L254) | Orthogonality to Hamming close pair |
| [Theorem 1 · p. 5](https://arxiv.org/pdf/2209.04881#page=5) | partial | [decode](Papers/Attention/Main.lean#L24) | Decoder, no machine lower bound |
| [Theorem 2 · p. 6](https://arxiv.org/pdf/2209.04881#page=6) | partial | [soft_reduction](Papers/Attention/Main.lean#L177) | Decoder, no machine lower bound |
| [Theorem 3 · p. 7](https://arxiv.org/pdf/2209.04881#page=7) | partial | [missed](Papers/Attention/Window.lean#L9), [covers](Papers/Attention/Window.lean#L40), [sliding](Papers/Attention/Window.lean#L59), [rectangular](Papers/Attention/Window.lean#L99) | Appendix B misses pairs. Replacement covers all block pairs with mixed errors. Budget for q ≤ m, no machine lower bound |
| [Theorem 4 · p. 8](https://arxiv.org/pdf/2209.04881#page=8) | partial | [rbf](Papers/Attention/Main.lean#L281) | Relative-error decoder for bounded integer squared distances |
| [Lemma 4 · p. 8](https://arxiv.org/pdf/2209.04881#page=8) | direct | [lemma4](Papers/Attention/Main.lean#L373) | All value columns, ordered tensors and a real arithmetic gate count for fixed degree |
| [Lemma 5 · p. 8](https://arxiv.org/pdf/2209.04881#page=8) | direct | [lemma5](Papers/Attention/Main.lean#L381) | Row sums with one constant channel, including preprocessing and gate count |
| [Theorem 5 (Section 5) · p. 8](https://arxiv.org/pdf/2209.04881#page=8) | direct | [theorem5](Papers/Attention/Main.lean#L449) | Normalized polynomial attention on its domain of nonzero row sums, fixed degree and unit-cost real arithmetic |
| [Corollary 1 · p. 9](https://arxiv.org/pdf/2209.04881#page=9) | direct | [corollary1](Papers/Attention/Main.lean#L485) | Finite Taylor coefficients, fixed degree and nonzero denominators. No uniform approximation claim |
| [Theorem 6 · p. 13](https://arxiv.org/pdf/2209.04881#page=13) | partial | [theorem6](Papers/Attention/Main.lean#L267) | Entry errors to row threshold with additive and relative terms |
| [Lemma 6 · p. 16](https://arxiv.org/pdf/2209.04881#page=16) | partial | [lemma6](Papers/Attention/Blocks.lean#L44) | Cyclic reduction and corrected total budget for k ≤ n. SETH transfer and machine model remain open |
| [Theorem 5 (Appendix G) · p. 16](https://arxiv.org/pdf/2209.04881#page=16) | partial | [additive_rbf](Papers/Attention/Main.lean#L504) | Separation at the stated additive tolerance for integer distances and threshold at most d. SETH transfer remains open |
