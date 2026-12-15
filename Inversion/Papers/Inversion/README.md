# On The Fine-Grained Hardness of Inverting Generative Models

[Original paper (2023)](https://arxiv.org/pdf/2309.05795) · [Lean source](Main.lean) · [Index](../../README.md)

[Statement map](../../Coverage.md#inversion) · [Declaration index](../../Inventory.md#inversion)

## Binary and real inversion reductions

Sign splitting preserves every positive integer power of the residual norm. The CVP equivalence keeps both comparisons inclusive. A separate finite cutoff theorem explains when a strict test suffices. The result `clique_rows` accounts for the weighted edge and nonedge rows. A continuous barrier forces exact binary outputs from the real-input gadget.

## Theorem 1, k-SAT to binary inversion

Each literal contributes −1 when satisfied and +1 otherwise. With bias 1 minus clause length the ReLU vanishes exactly for satisfied clauses. The sum network reaches zero exactly when the formula has a satisfying assignment. The encoding permits repeated variables and empty clauses.

## Scope and limitations

The ETH and SETH computational lower bounds, efficient choice of strict threshold with controlled bit size, and the complete graph encoding including cardinality constraints remain open.

Build from the repository root with `lake build Papers.Inversion.Main`.

The SHA-256 digest of the consulted PDF is `958030d24e1288d735e221f73682fce404017434628153cb488c97035de41b41`.
