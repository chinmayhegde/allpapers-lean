"""Compile one exported project. Reject holes, unimported modules and hidden dependencies."""
from pathlib import Path
import re
import subprocess

root = Path(__file__).resolve().parent.parent
sources = [root/'Papers.lean', *sorted((root/'Papers').rglob('*.lean'))]
expected = {'.'.join(path.relative_to(root).with_suffix('').parts) for path in sources}
for path in sources:
    if re.search(r'\b(sorry|admit|axiom|unsafe|native_decide|implemented_by)\b', path.read_text()):
        raise SystemExit(f'Forbidden construct in {path}')
subprocess.run(['lake', 'build', 'Papers'], cwd=root, check=True)
proc = subprocess.run(['lake', 'env', 'lean', '-DwarningAsError=true', 'scripts/Audit.lean'],
                      cwd=root, text=True, stdout=subprocess.PIPE)
print(proc.stdout,end='')
proc.check_returncode()
checked = set(re.findall(r'^AUDIT (\S+) \d+$', proc.stdout, re.M))
if expected != checked:
    raise SystemExit(f'Unexpected modules {expected ^ checked}')
print(f'All {len(sources)} Lean modules compiled and audited.')
