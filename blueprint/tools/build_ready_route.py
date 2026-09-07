#!/usr/bin/env python3
"""Generate the current mathematical route and validate its declared closure.

This checks documentation structure, not mathematical validity or Lean proofs.
"""
from pathlib import Path
import hashlib,json
bp=Path(__file__).resolve().parents[1]
idx=json.loads((bp/'proofs/proof-index.json').read_text())
plan=json.loads((bp/'proofs/proof-step-plan.json').read_text())
audit=json.loads((bp/'proofs/dependency-instantiations.json').read_text())
items={x['supplement_label']:x for x in idx['statements']}
spec={x['id']:x for x in plan['steps']}
root=audit['root'];done=set();stack=[];order=[]
def deps(k):
    return sorted(set(items[k]['declared_cross_references']) | set(spec.get(k,{}).get('additional_proof_dependencies',[])))
def visit(k):
    assert k in items, k
    assert k not in stack, 'Current-route cycle: '+str(stack+[k])
    if k in done:return
    stack.append(k)
    for d in deps(k):visit(d)
    stack.pop();done.add(k);order.append(k)
visit(root)
proofs=[k for k in order if items[k]['kind']!='definition']
assert set(proofs)<=set(spec), 'Missing explicit proof-step contract'
packages=sorted({p for k in proofs for p in spec[k]['prerequisite_packages']})
assert not set(packages)&set(audit['forbidden_current_packages'])
for application in audit['instantiations']:
    assert set(application['conditional_steps']+application['discharge_steps'])<=done
source=bp/'proofs/detailed_proofs.tex'
assert hashlib.sha256(source.read_bytes()).hexdigest()==idx['source_sha256']
rows=[]
for k in order:
    x=items[k]
    rows.append({'id':k,'kind':x['kind'],'dependencies':deps(k),
                 'proposed_file':spec.get(k,{}).get('proposed_file'),
                 'source':{'path':x['path'],'line':x['line']},
                 'prerequisite_packages':spec.get(k,{}).get('prerequisite_packages',[])})
payload={'scope':'Current complete written mathematical route, not Lean or mathematical verification by this script.',
 'root':root,'mathlib_commit':json.loads((bp/'manifest.json').read_text())['mathlib_commit'],
 'source_sha256':idx['source_sha256'],'proof_count':len(proofs),
 'definition_count':len(order)-len(proofs),'topological_order':order,
 'primitive_and_constructed_packages':packages,'steps':rows,
 'unused_supplement_statements':sorted(set(items)-done),
 'instantiation_audit':'blueprint/proofs/dependency-instantiations.json',
 'kernel_verified':False}
(bp/'proofs/ready-route.json').write_text(json.dumps(payload,indent=2)+'\n')
lines=['# Current route for autoformalization','',
 'Use this route for the unchanged `HotSpots.main`. It contains the selected mathematical proofs and definitions, in dependency order. The earlier 115-node graph and its broad input packages remain historical context; do not implement unused stochastic or Poisson alternatives to satisfy that older graph.','',
 f'The route contains {len(proofs)} written proof units and {len(order)-len(proofs)} local definition. Every proof unit has an explicit statement, proof, dependencies and acceptance conditions in the canonical supplement and proof-step plan. This is mathematical preparation; no new Lean implementation or kernel check has been performed.','',
 'The reviewed conditional-premise applications are recorded in `proofs/dependency-instantiations.json`; the primitive source evidence and parameter audit are explained in `MATHLIB_DETERMINISTIC_LOWER.md` and `READINESS_AUDIT.md`. The JSON graph excludes all reflected-SDE, stochastic-calculus, diffusion-identification and optional Poisson packages.','',
 '## Dependency order','']
for j,k in enumerate(order,1):
    x=items[k];loc=spec.get(k,{}).get('proposed_file','Local mathematical definition')
    lines.append(f'{j}. `{k}` — `{loc}`; [canonical proof](proofs/detailed_proofs.tex), line {x["line"]}.')
lines+=['','## Retained alternatives outside this route','',
 ', '.join('`'+k+'`' for k in sorted(set(items)-done))+'.','',
 'These alternatives are not silently certified. Conditional path statements remain conditional; broader general theorems that are unnecessary for the unchanged target remain outside the route.','',
 'Regenerate after the standard indexer and step-plan builder with `python3 blueprint/tools/build_ready_route.py`. The script checks declared closure, acyclicity, contracts and exclusion of the unused packages; it does not check the mathematical deductions.']
(bp/'READY_ROUTE.md').write_text('\n'.join(lines)+'\n')
print(json.dumps({'root':root,'proofs':len(proofs),'definitions':len(order)-len(proofs),'acyclic':True,'unused_stochastic_packages':True,'kernel_verified':False}))
