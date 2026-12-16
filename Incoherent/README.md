# Signal Recovery on Incoherent Manifolds

[Original paper](https://arxiv.org/pdf/1202.1595) · [Proof notes](Papers/Incoherent/README.md) · [Main module](Papers/Incoherent/Main.lean) · [Statement map](Coverage.md) · [All declarations](Inventory.md)

4 direct · 2 partial · 3 corrected · 0 refuted · 0 open

The [SPIN analysis](Papers/Incoherent/README.md) gives checked counterexamples to the noisy recurrence and stopping time, revised convergence bounds, sparse recovery and a conditional random embedding theorem.

This folder is an independent Lean 4.19.0 project. It includes its shared proofs, the Mathlib revision lock and a kernel dependency audit. The counts classify surveyed source labels. A successful build verifies only the declarations in this project. See the proof notes for corrected claims and limitations.

Run these commands here with elan, Git and Python 3 installed.

```sh
lake exe cache get
python3 scripts/check_paper.py
```

The script builds the aggregate import for this paper, checks the exact module list, and rejects any transitive proof dependency outside `propext`, `Classical.choice` and `Quot.sound`. No sibling folder is needed.
