"""Check an exact upstream revision without installing or changing dependencies.

Downloads its source archive into memory, scans Mathlib .lean files, and records
the search evidence. No checkout or build is performed.
"""
import ast
from datetime import datetime, timezone
import hashlib, io, json, re, tarfile, urllib.request
from pathlib import Path

folder = Path(__file__).resolve().parent
head = json.loads((folder / 'upstream-head.json').read_text())
syntax = ast.parse((folder / 'mathlib_scan.py').read_text())
patterns = next(ast.literal_eval(node.value) for node in syntax.body
                if isinstance(node, ast.Assign) and any(
                    isinstance(target, ast.Name) and target.id == 'patterns'
                    for target in node.targets))
compiled = {name: re.compile(pattern, re.I) for name, pattern in patterns.items()}
hits = {name: [] for name in patterns}
url = 'https://codeload.github.com/leanprover-community/mathlib4/tar.gz/' + head['sha']
with urllib.request.urlopen(urllib.request.Request(url, headers={'User-Agent': 'HotSpots-proof-audit'}), timeout=60) as response:
    archive = response.read()
print('Downloaded source archive:', len(archive), 'bytes', flush=True)
count = 0
with tarfile.open(fileobj=io.BytesIO(archive), mode='r:gz') as tar:
    for member in tar:
        path = member.name.split('/', 1)[-1]
        if not member.isfile() or not path.startswith('Mathlib/') or not path.endswith('.lean'):
            continue
        count += 1
        content = tar.extractfile(member).read().decode()
        active = {name: pattern for name, pattern in compiled.items() if pattern.search(content)}
        if not active:
            continue
        for n, line in enumerate(content.splitlines(), 1):
            for name, pattern in active.items():
                if pattern.search(line):
                    hits[name].append({'file': path, 'line': n, 'text': line.strip()})
result = {
    'checked_at_utc': datetime.now(timezone.utc).isoformat(),
    'upstream': head,
    'source_archive_sha256': hashlib.sha256(archive).hexdigest(),
    'files_searched': count,
    'compiled': False,
    'searches': {name: {'regex': patterns[name], 'count': len(hits[name]), 'matches': hits[name]}
                 for name in patterns},
}
(folder / 'upstream-search-evidence.json').write_text(json.dumps(result, indent=2, ensure_ascii=False) + '\n')
print('Searched', count, 'files')
for name, entry in result['searches'].items():
    print(name, entry['count'])
