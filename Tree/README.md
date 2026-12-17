# Nearly Linear-Time Model-Based Compressive Sensing

[Original paper](https://chinmayhegde.github.io/assets/papers/icalp_modelcs.pdf) · [Proof notes](Papers/Tree/README.md) · [Main module](Papers/Tree/Main.lean) · [Statement map](Coverage.md) · [All declarations](Inventory.md)

7 direct · 6 partial · 2 corrected · 0 refuted · 2 open

The [proof notes](Papers/Tree/README.md) cover the tree partition, greedy head bound, Pareto sweep, reconstruction and corrected tail scan. They document boundary cases and the outstanding runtime proofs.

This folder is an independent Lean 4.19.0 project. It includes its shared proofs, the Mathlib revision lock and a kernel dependency audit. The counts classify surveyed source labels. A successful build verifies only the declarations in this project. See the proof notes for corrected claims and limitations.

Run these commands here with elan, Git and Python 3 installed.

```sh
lake exe cache get
python3 scripts/check_paper.py
```

The script builds the aggregate import for this paper, checks the exact module list, and rejects any transitive proof dependency outside `propext`, `Classical.choice` and `Quot.sound`. No sibling folder is needed.
