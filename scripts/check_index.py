"""Check the repository index against paper sources, logs and statement maps.

With --build, also run every paper's local compile and axiom audit, comparing
the freshly generated module counts with the checked-in verification log.
"""

import argparse
from collections import Counter
from hashlib import sha256
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
STATUSES = ("direct", "partial", "corrected", "refuted", "open")
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def fingerprint(directory):
    files = [directory / name for name in
             ("Papers.lean", "lean-toolchain", "lakefile.toml", "lake-manifest.json")]
    files.extend((directory / "Papers").rglob("*.lean"))
    files.extend((directory / "scripts").rglob("*.lean"))
    digest = sha256()
    for path in sorted(files, key=lambda p: p.relative_to(directory).parts):
        digest.update(path.relative_to(directory).as_posix().encode("utf-8") + b"\0")
        digest.update(sha256(path.read_bytes()).digest())
    return digest.hexdigest()[:16]


def audit(directory, log):
    sources = [directory / "Papers.lean", *(directory / "Papers").rglob("*.lean")]
    expected = {".".join(p.relative_to(directory).with_suffix("").parts) for p in sources}
    rows = re.findall(r"^AUDIT (\S+) (\d+)$", log, re.M)
    counts = {name: int(n) for name, n in rows}
    if len(counts) != len(rows) or counts.keys() != expected:
        raise ValueError(f"{directory.name} has duplicate or mismatched modules")
    n = sum(counts.values())
    match = re.search(rf"^Checked {n} declarations including generated helpers\. Axioms #\[(.*?)\]$",
                      log, re.M)
    if not match or not set(match[1].split(", ")).issubset(ALLOWED):
        raise ValueError(f"{directory.name} has a missing or unexpected dependency summary")
    if not log.rstrip().endswith(f"All {len(counts)} Lean modules compiled and audited."):
        raise ValueError(f"{directory.name} is missing its audit footer")
    return counts


def check(directory, build):
    counts = audit(directory, (directory / "verification.txt").read_text(encoding="utf-8"))
    if build:
        result = subprocess.run([sys.executable, "scripts/check_paper.py"], cwd=directory,
                                stdout=subprocess.PIPE, text=True)
        if result.returncode:
            print(result.stdout, file=sys.stderr)
            result.check_returncode()
        if counts != audit(directory, result.stdout):
            raise ValueError(f"{directory.name} has stale verification counts")
    coverage = (directory / "Coverage.md").read_text(encoding="utf-8")
    entries = [line.split("|")[2].strip() for line in coverage.splitlines() if line.startswith("| [")]
    c = Counter(entries)
    if not entries or c.keys() - set(STATUSES):
        raise ValueError(f"{directory.name} contains missing or unknown status labels")
    labels = " · ".join(f"{c[s]} {s}" for s in STATUSES)
    if labels not in (directory / "README.md").read_text(encoding="utf-8"):
        raise ValueError(f"{directory.name} has stale coverage totals")
    return len(counts), sum(counts.values()), c


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", action="store_true", help="run each local Lean audit")
    args = parser.parse_args()
    index = (ROOT / "README.md").read_text(encoding="utf-8")
    directories = sorted(p.parent for p in ROOT.glob("*/lakefile.toml"))
    table = [line for line in index.splitlines() if line.startswith("| [")]
    if not directories or len(table) != len(directories):
        raise ValueError("The project table and filesystem disagree")
    total = Counter()
    modules = declarations = 0
    for directory in directories:
        n, m, c = check(directory, args.build)
        h = fingerprint(directory)
        row = f"]({directory.name}/README.md) | {n} | {m:,} | Pass | `{h}` |"
        if not any(line.endswith(row) for line in table):
            raise ValueError(f"Update the index entry ending with {row}")
        modules += n
        declarations += m
        total.update(c)
        print(f"{directory.name:18} {n:3} modules  {m:5} declarations  {h}", flush=True)
    labels = " · ".join(f"{total[s]} {s}" for s in STATUSES)
    if labels not in index:
        raise ValueError(f"Expected repository totals {labels}")
    print(f"{len(directories)} projects, {modules} modules, {declarations} declarations")
    print(labels)


if __name__ == "__main__":
    main()
