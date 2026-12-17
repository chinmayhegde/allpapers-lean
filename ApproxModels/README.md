# Approximation Algorithms for Model-Based Compressive Sensing

[Original paper](https://arxiv.org/pdf/1406.1579) · [Proof notes](Papers/ApproxModels/README.md) · [AM-IHT](Papers/ApproxModels/IHT.lean) · [EMD search](Papers/ApproxModels/Tail.lean) · [CEMD head](Papers/ApproxModels/Greedy.lean) · [Gaussian recovery](Papers/ApproxModels/Sampling.lean) · [Statement map](Coverage.md) · [All declarations](Inventory.md)

11 direct · 4 partial · 6 corrected · 0 refuted · 4 open

This folder is an independent Lean 4.19.0 project. It includes its shared proofs, the Mathlib revision lock and a kernel dependency audit. The counts classify surveyed source labels. A successful build verifies only the declarations in this project. See the proof notes for corrected claims and limitations.

Run these commands here with elan, Git and Python 3 installed.

```sh
lake exe cache get
python3 scripts/check_paper.py
```

The script builds the aggregate import for this paper, checks the exact module list, and rejects any transitive proof dependency outside `propext`, `Classical.choice` and `Quot.sound`. No sibling folder is needed.
