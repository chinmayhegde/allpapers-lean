# Fast Recovery from a Union of Subspaces

[Original paper](https://chinmayhegde.github.io/assets/papers/structured_subspaces.pdf) · [Proof notes](Papers/Subspaces/README.md) · [Recovery](Papers/Subspaces/Recovery.lean) · [Histogram tail](Papers/Subspaces/Histogram.lean) · [Histogram head](Papers/Subspaces/Head.lean) · [Grid projections](Papers/Subspaces/ProjectionPair.lean) · [Statement map](Coverage.md) · [All declarations](Inventory.md)

5 direct · 7 partial · 9 corrected · 0 refuted · 2 open

This folder is an independent Lean 4.19.0 project. It includes its shared proofs, the Mathlib revision lock and a kernel dependency audit. The counts classify surveyed source labels. A successful build verifies only the declarations in this project. See the proof notes for corrected claims and limitations.

Run these commands here with elan, Git and Python 3 installed.

```sh
lake exe cache get
python3 scripts/check_paper.py
```

The script builds the aggregate import for this paper, checks the exact module list, and rejects any transitive proof dependency outside `propext`, `Classical.choice` and `Quot.sound`. No sibling folder is needed.
