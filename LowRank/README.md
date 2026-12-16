# Fast Low-Rank Matrix Estimation without the Condition Number

[Original paper](https://arxiv.org/pdf/1712.03281) · [Proof notes](Papers/LowRank/README.md) · [All modules](Papers.lean) · [Statement map](Coverage.md) · [All declarations](Inventory.md)

3 direct · 6 partial · 5 corrected · 0 refuted · 0 open

This folder is an independent Lean 4.19.0 project. It includes its shared proofs, the Mathlib revision lock and a kernel dependency audit. The counts classify surveyed source labels. A successful build verifies only the declarations in this project. See the proof notes for corrected claims and limitations.

Run these commands here with elan, Git and Python 3 installed.

```sh
lake exe cache get
python3 scripts/check_paper.py
```

The script builds the aggregate import for this paper, checks the exact module list, and rejects any transitive proof dependency outside `propext`, `Classical.choice` and `Quot.sound`. No sibling folder is needed.
