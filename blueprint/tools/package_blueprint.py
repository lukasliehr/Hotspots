#!/usr/bin/env python3
"""Package the documents, existing target and pinned configuration for handoff."""
from pathlib import Path
import hashlib,json,re,shutil,zipfile
root=Path(__file__).resolve().parents[2]
bp=root/'blueprint'
out=root/'output'
(out/'pdf').mkdir(parents=True,exist_ok=True)
shutil.copy2(bp/'proofs/build/detailed_proofs.pdf',bp/'proofs/detailed_proofs.pdf')
shutil.copy2(bp/'proofs/build/detailed_proofs.pdf',out/'pdf/hotspots_detailed_proofs.pdf')
shutil.copy2(bp/'print/print.pdf',out/'pdf/convex_hot_spots_blueprint.pdf')
files=set()
for p in bp.rglob('*'):
 if not p.is_file():continue
 rel=p.relative_to(bp)
 if '__pycache__' in rel.parts or p.name=='.DS_Store' or p.suffix in {'.paux','.pyc'}:continue
 if rel.parts[0]=='print' and p.name not in {'print.pdf','print.log'}:continue
 if rel.parts[:2]==('proofs','build') and p.name not in {'detailed_proofs.log','compile.log'}:continue
 files.add(p)
manifest=json.loads((bp/'manifest.json').read_text())
files.update(root/f for f in manifest['source_hashes'])
audit=root/'verification/tex-proof-audit'
if audit.exists():files.update(p for p in audit.rglob('*') if p.is_file() and p.name!='.DS_Store')
for p in (root/'verification').glob('*'):
 if p.is_file() and ('StatementAudit' in p.name or 'statement-audit' in p.name):files.add(p)
hashes={str(p.relative_to(root)):hashlib.sha256(p.read_bytes()).hexdigest() for p in sorted(files)}
proof_index=json.loads((bp/'proofs/proof-index.json').read_text())
step_plan=json.loads((bp/'proofs/proof-step-plan.json').read_text())
def pages(path):
 text=path.read_text(errors='replace')
 match=re.search(r'Output written on [\s\S]*?\((\d+) pages?,',text)
 assert match, 'Missing successful PDF output in '+str(path)
 return int(match[1])
ready=json.loads((bp/'proofs/ready-route.json').read_text())
delivery={'scope':'Completed written mathematical preparation and existing sources; no new Lean implementation or verification.',
 'mathematical_preparation_complete':True,'kernel_verified':False,
 'selected_route_proofs':ready['proof_count'],'selected_route_definitions':ready['definition_count'],
 'entrypoint':'blueprint/ACCOUNT_HANDOFF.md','proof_statements':proof_index['statement_count'],'further_proof_steps':step_plan['step_count'],
 'pdf_pages':{'proof_supplement':pages(bp/'proofs/build/detailed_proofs.log'),'main_blueprint':pages(bp/'print/print.log')},'file_hashes':hashes}
manifest_text=json.dumps(delivery,indent=2)+'\n'
archive=out/'hotspots_blueprint.zip'
with zipfile.ZipFile(archive,'w',zipfile.ZIP_DEFLATED,compresslevel=9) as z:
 for p in sorted(files):z.write(p,p.relative_to(root))
 z.writestr('delivery-manifest.json',manifest_text)
(out/'hotspots_blueprint_manifest.json').write_text(manifest_text)
print(json.dumps({'archive':str(archive),'file_count':len(files)+1,'bytes':archive.stat().st_size}))
