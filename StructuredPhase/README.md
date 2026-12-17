# Fast, Sample-Efficient Algorithms for Structured Phase Retrieval

[Original paper](https://chinmayhegde.github.io/assets/papers/fastphaseNIPS.pdf) · [Proof notes](Papers/StructuredPhase/README.md) · [Main module](Papers/StructuredPhase/Main.lean) · [Statement map](Coverage.md) · [All declarations](Inventory.md)

0 direct · 2 partial · 2 corrected · 0 refuted · 0 open

[Proof notes](Papers/StructuredPhase/README.md) cover the Appendix D counterexample, spectral initialization, both residual conventions and the Gaussian descent guarantees. [Pipeline.lean](Papers/StructuredPhase/Pipeline.lean) states the remaining entrywise tail condition.

This folder is an independent Lean 4.19.0 project. It includes its shared proofs, the Mathlib revision lock and a kernel dependency audit. The counts classify surveyed source labels. A successful build verifies only the declarations in this project. See the proof notes for corrected claims and limitations.

Run these commands here with elan, Git and Python 3 installed.

```sh
lake exe cache get
python3 scripts/check_paper.py
```

The script builds the aggregate import for this paper, checks the exact module list, and rejects any transitive proof dependency outside `propext`, `Classical.choice` and `Quot.sound`. No sibling folder is needed.
