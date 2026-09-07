#!/usr/bin/env python3
"""Produce reviewable proof-step contracts. Does not run Lean or verify mathematics."""
from pathlib import Path
import json
bp=Path(__file__).resolve().parents[1]
index=json.loads((bp/'proofs/proof-index.json').read_text())
spec=json.loads((bp/'proofs/expansion-specs.json').read_text())
all_items={x['supplement_label']:x for x in index['statements']}
steps={}
for entry in spec['steps']:
    item=all_items[entry['id']]
    deps=sorted(set(item['declared_cross_references']+entry['additional_proof_dependencies']))
    assert set(deps)<=set(all_items), (entry['id'],deps)
    steps[entry['id']]={**entry,'dependencies':deps,
        'source':{'path':item['path'],'line':item['line'],'sha256':index['source_sha256']},
        'blueprint_nodes_addressed':item['blueprint_nodes'],
        'statement_tex':item['statement_tex'],'prerequisites_tex':item['prerequisites_tex'],
        'proof_tex':item['proof_tex'],
        'required_evidence_for_completion':['Exact statement and fully qualified declaration',
          'Successful pinned compiler command and output','Axiom and dependency closure check',
          'No new mathematical assumptions and no unfinished dependency']}
    assert set(entry['prerequisite_packages'])<=set(spec['prerequisite_packages'])
order=[]
active=[]
def visit(k):
    assert k not in active, 'Proof-step dependency cycle: '+str(active+[k])
    if k in order:return
    active.append(k)
    for d in steps[k]['dependencies']:
        if d in steps:visit(d)
    active.pop();order.append(k)
for k in steps:visit(k)
# A theorem DAG may still produce circular imports when proofs share files.
module_deps={x['proposed_file']:set() for x in steps.values()}
for x in steps.values():
 for d in x['dependencies']:
  if d in steps and steps[d]['proposed_file']!=x['proposed_file']:
   module_deps[x['proposed_file']].add(steps[d]['proposed_file'])
module_order=[]
module_active=[]
def visit_module(m):
 assert m not in module_active, 'Local proposed-file cycle: '+str(module_active+[m])
 if m in module_order:return
 module_active.append(m)
 for d in sorted(module_deps[m]):visit_module(d)
 module_active.pop();module_order.append(m)
for m in sorted(module_deps):visit_module(m)
result={'scope':'Acyclic local proof-step plan, not an unconditional proof or Lean verification.',
        'source_sha256':index['source_sha256'],'step_count':len(steps),'kernel_verified':False,
        'topological_order':order,'prerequisite_packages':spec['prerequisite_packages'],
        'proposed_module_topological_order':module_order,
        'proposed_module_dependencies':{m:sorted(ds) for m,ds in sorted(module_deps.items())},
        'steps':[steps[k] for k in order]}
(bp/'proofs/proof-step-plan.json').write_text(json.dumps(result,indent=2)+'\n')
lines=['# Further proof steps for autoformalization','',
 f'These {len(steps)} steps refine the existing 115-node blueprint. The TeX proofs are authoritative mathematical text; the JSON plan repeats their statements and proofs, records dependencies, and gives acceptance conditions. None is kernel checked. Prerequisite packages are obligations to discharge, never declarations to add as axioms.','',
 f'Read proofs/proof-step-plan.json alongside proofs/proof-index.json. The latter contains all {index["statement_count"]} supplement statements. This larger plan includes unused alternatives. READY_ROUTE.md selects the complete current mathematical route; proofs/dependency-instantiations.json records its reviewed conditional applications. No kernel verification is claimed.','',
 'The local characteristic proof specializes the original generic transport input to the radial-sign case actually used by the wings. An agent can use this specialization after verifying the application and updating dependencies; it must not mark the broader original input proved by that specialization.','',
 f'The local proposed-file graph has {len(module_order)} modules and is also acyclic. The validator checks its union with the main 44-module plan. Scalar interval weak/AC facts, the elementary Lipschitz weak-derivative fact and the exact form/source equivalence belong before spectrum in DomainSobolev; spectrum does not import the later heat or transport files.','',
 '## Implementation order','']
for i,k in enumerate(order,1):
 x=steps[k]
 lines += [f'### {i}. {k}','',f"Proposed location: `{x['proposed_file']}`. Status: {x['readiness']}.",'',
           'Dependencies: '+(', '.join('`'+d+'`' for d in x['dependencies']) or 'No earlier supplement lemma named.')+'.','',
           'Prerequisite packages: '+', '.join('`'+d+'`' for d in x['prerequisite_packages'])+'.','',
           f"Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `{k}`.",'']
 if x.get('formalization_context'):
  lines += ['Context and hypotheses: '+x['formalization_context'],'']
 lines += ['- '+a for a in x['acceptance_conditions']]+['']
lines += ['## Prerequisite package meanings','']
for k,v in spec['prerequisite_packages'].items(): lines += ['- **'+k+'**: '+v]
lines += ['', '## Regeneration','',
 'From the project root, run the indexer, this plan builder, and then the main blueprint generator. They generate documentation and metadata only:', '',
 '    python3 blueprint/tools/index_proof_expansions.py',
 '    python3 blueprint/tools/build_proof_step_plan.py',
 '    python3 blueprint/tools/build_blueprint.py','',
 'The canonical human-edited inputs are proofs/detailed_proofs.tex and proofs/expansion-specs.json. Preserve formal proof evidence outside generated files before regeneration.']
(bp/'AUTOFORMALIZATION_STEPS.md').write_text('\n'.join(lines)+'\n')
print(json.dumps({'proof_steps':len(steps),'acyclic':True,'kernel_verified':False}))
