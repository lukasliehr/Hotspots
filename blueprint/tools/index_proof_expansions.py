#!/usr/bin/env python3
"""Index authored arguments and their declared local dependencies, not proof validity."""
from pathlib import Path
import hashlib
import json
import re

bp = Path(__file__).resolve().parents[1]
source = bp / 'proofs/detailed_proofs.tex'
text = source.read_text()
pattern = re.compile(r'\\begin\{(definition|lemma|corollary|proposition|theorem)\}(.*?)\\end\{\1\}', re.S)
matches = list(pattern.finditer(text))

def argument(s, command):
    m = re.search(r'\\' + command + r'\{', s)
    if not m:
        return None
    start = m.end()
    depth, i = 1, start
    while depth:
        if s[i] == '{': depth += 1
        elif s[i] == '}': depth -= 1
        i += 1
    return s[start:i-1]

items, mapping = [], {}
for i, match in enumerate(matches):
    label = argument(match[2], 'label')
    if not label:
        continue
    # Never attach a later theorem's proof to a preceding theorem without a proof.
    rest = text[match.end():matches[i+1].start() if i+1 < len(matches) else len(text)]
    bp_ids = re.match(r'\s*\\bp\{([^}]+)\}', rest)
    ids = bp_ids[1].split(',') if bp_ids else []
    proof = re.search(r'\\begin\{proof\}(.*?)\\end\{proof\}', rest, re.S)
    before_proof = rest[:proof.start()] if proof else rest
    ref = {'supplement_label': label, 'path': 'blueprint/proofs/detailed_proofs.tex',
           'line': text.count('\n', 0, match.start()) + 1,
           'status': 'written_argument_not_kernel_verified'}
    proof_text = proof[1].strip() if proof and match[1] != 'definition' else None
    assert match[1] == 'definition' or proof_text, 'Missing local proof: ' + label
    prerequisites = argument(before_proof, 'requires')
    refs = sorted(set(re.findall(r'\\ref\{([^}]+)\}', match[2] + before_proof + (proof_text or ''))) - {label})
    items.append({**ref, 'kind': match[1], 'blueprint_nodes': ids,
                  'statement_tex': match[2].strip(), 'prerequisites_tex': prerequisites,
                  'declared_cross_references': refs, 'proof_tex': proof_text})
    for node in ids:
        mapping.setdefault(node, []).append(ref)
labels = re.findall(r'\\label\{([^}]+)\}', text)
refs = re.findall(r'\\(?:eq)?ref\{([^}]+)\}', text)
assert len(set(labels)) == len(labels)
assert set(refs) <= set(labels)
payload = {'scope': 'Authored mathematical constructions and retained conditional alternatives. READY_ROUTE.md selects the complete current route. No Lean kernel check.',
    'source_sha256': hashlib.sha256(source.read_bytes()).hexdigest(),
    'statement_count': len(items), 'blueprint_nodes_addressed': len(mapping),
    'blueprint_node_expansions': mapping, 'statements': items}
(bp / 'proofs/proof-index.json').write_text(json.dumps(payload, indent=2) + '\n')
print(json.dumps({'statements': len(items), 'nodes_addressed': len(mapping)}))
