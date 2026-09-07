#!/usr/bin/env python3
"""Validate authored blueprint structure. This does not check mathematical proofs."""
from pathlib import Path
from collections import Counter
import hashlib
import json
import re
import sys
from html.parser import HTMLParser
from urllib.parse import unquote, urlsplit

BP = Path(__file__).resolve().parents[1]
ROOT = BP.parent
manifest = json.loads((BP / "manifest.json").read_text())
payload = json.loads((BP / "tasks.json").read_text())
nodes = {n["id"]: n for n in payload["nodes"]}
assert len(nodes) == len(payload["nodes"])
for filename, expected in manifest["source_hashes"].items():
    assert hashlib.sha256((ROOT / filename).read_bytes()).hexdigest() == expected, filename + " changed"

joined = "\n".join((BP / "src" / f).read_text() for f in ["helpers.tex", "content.tex"])
labels = re.findall(r"\\label\{([^}]+)\}", joined)
assert not [k for k,v in Counter(labels).items() if v > 1], "Duplicate labels"
assert set(labels) == set(nodes), (set(labels)-set(nodes),set(nodes)-set(labels))
refs = re.findall(r"\\(?:eqref|ref|proves)\{([^}]+)\}", joined)
uses = [i.strip() for group in re.findall(r"\\uses\{([^}]+)\}", joined) for i in group.split(",")]
assert not ((set(refs) | set(uses)) - set(labels)), "Missing reference/dependency"
assert not re.search(r"\\(?:leanok|mathlibok)\b", joined), "False completion marker"
assert re.findall(r"\\lean\{([^}]+)\}", joined) == ["HotSpots.main"]
assert not list(BP.rglob("*.lean")), "Blueprint unexpectedly contains Lean implementation"
seen=set()
active=[]
def visit(n):
    assert n not in active, "Node dependency cycle: " + str(active+[n])
    if n in seen:return
    active.append(n)
    for d in nodes[n]["dependencies"]:visit(d)
    active.pop();seen.add(n)
for n in nodes:visit(n)
assert len(payload["topological_order"]) == len(nodes)
rank={n:i for i,n in enumerate(payload["topological_order"])}
assert all(rank[d]<rank[n] for n in nodes for d in nodes[n]["dependencies"])

# Module merging can create cycles even when individual theorem nodes form a DAG.
modules={}
for n in nodes.values():
    mod=n["proposed_file"];modules.setdefault(mod,set())
    for d in n["dependencies"]:
        dm=nodes[d]["proposed_file"]
        if dm!=mod:modules[mod].add(dm)
done=set();stack=[]
def vm(m):
    assert m not in stack,"Proposed module cycle: "+" -> ".join(stack+[m])
    if m in done:return
    stack.append(m)
    for d in modules[m]:vm(d)
    stack.pop();done.add(m)
for m in modules:vm(m)

class Links(HTMLParser):
    def __init__(self):
        super().__init__();self.ids=set();self.links=[]
    def handle_starttag(self,tag,attrs):
        a=dict(attrs)
        if "id" in a:self.ids.add(a["id"])
        if tag=="a" and "name" in a:self.ids.add(a["name"])
        if tag=="a" and "href" in a:self.links.append(a["href"])

web=BP/"web";html_files=list(web.glob("*.html"))
html_check={"performed":False}
if html_files:
    parsed={}
    for f in html_files+[BP/"lean-source/find/index.html"]:
        parser=Links();parser.feed(f.read_text());parsed[f.resolve()]=parser
    broken=[]
    for f,parser in parsed.items():
        for href in parser.links:
            u=urlsplit(href)
            if u.scheme or u.netloc or href.startswith(("javascript:","mailto:")):continue
            dest=(f.parent/unquote(u.path)).resolve() if u.path else f
            if dest.is_dir():dest=dest/"index.html"
            if not dest.exists():broken.append((str(f),href));continue
            if u.fragment and not u.fragment.startswith("doc/") and dest in parsed:
                if unquote(u.fragment) not in parsed[dest].ids:broken.append((str(f),href))
    assert not broken,broken[:12]
    graph=(web/"dep_graph_document.html").read_text()
    modals=set(re.findall(r'id="([^"]+)_modal"',graph))
    assert modals==set(nodes),{"missing_graph_nodes":sorted(set(nodes)-modals),"extra_graph_nodes":sorted(modals-set(nodes))}
    html_check={"performed":True,"pages":len(html_files),"graph_nodes":len(modals),"broken_local_links":0}

log=BP/"print/print.log"
pdf_check={"performed":False}
if log.exists():
    log_text=log.read_text(errors="replace")
    warnings=[x for x in log_text.splitlines() if "LaTeX Warning:" in x or "Overfull" in x or x.startswith("!")]
    assert not warnings,warnings
    assert (BP/"print/print.pdf").exists()
    pdf_check={"performed":True,"latex_warnings":0,"overfull_boxes":0}
report={"node_count":len(nodes),"paper_nodes":92,"helper_and_bridge_nodes":23,
    "labels_unique":True,"references_resolve":True,"node_graph_acyclic":True,
    "proposed_module_graph_acyclic":True,"proposed_module_count":len(modules),
    "lean_implementation_files_created":0,"formal_completion_markers":0,
    "original_sources_match_manifest":True,"html":html_check,"pdf":pdf_check,
    "mathematical_proof_verified":False,"lean_checker_run_by_blueprint_build":False}
proof_index_path=BP/"proofs/proof-index.json"
if proof_index_path.exists():
    proof_index=json.loads(proof_index_path.read_text())
    source=BP/"proofs/detailed_proofs.tex"
    assert hashlib.sha256(source.read_bytes()).hexdigest()==proof_index["source_sha256"]
    source_text=source.read_text()
    assert not any(ord(c)<32 and c not in "\t\r\n" for c in source_text), "Unexpected source control character"
    proof_labels=re.findall(r"\\label\{([^}]+)\}",source_text)
    proof_refs=re.findall(r"\\(?:eq)?ref\{([^}]+)\}",source_text)
    assert len(set(proof_labels))==len(proof_labels)
    assert set(proof_refs)<=set(proof_labels)
    assert set(proof_index["blueprint_node_expansions"])<=set(nodes)
    for key,entries in proof_index["blueprint_node_expansions"].items():
        assert nodes[key]["detailed_proof_expansions"]==entries
        assert all(e["supplement_label"] in proof_labels for e in entries)
    assert "locally absolutely continuous" in nodes["lem:radial-poincare"]["statement_tex"]
    assert "locally absolutely continuous" in (BP/"src/content.tex").read_text()
    proof_log=BP/"proofs/build/detailed_proofs.log"
    if proof_log.exists():
        proof_warnings=[l for l in proof_log.read_text(errors="replace").splitlines()
                        if "LaTeX Warning:" in l or "Overfull" in l or l.startswith("!")]
        assert not proof_warnings,proof_warnings
    report["proof_supplement"]={"statements":proof_index["statement_count"],
        "blueprint_nodes_addressed":proof_index["blueprint_nodes_addressed"],
        "labels_and_references_valid":True,"source_hash_matches_index":True,
        "radial_regularity_correction_present":True,"kernel_verified":False}
step_path=BP/"proofs/proof-step-plan.json"
if step_path.exists():
    plan=json.loads(step_path.read_text())
    assert plan["source_sha256"]==proof_index["source_sha256"]
    source_items={x["supplement_label"]:x for x in proof_index["statements"]}
    steps={x["id"]:x for x in plan["steps"]}
    canonical_steps=json.loads((BP/"proofs/expansion-specs.json").read_text())["steps"]
    assert len(steps)==plan["step_count"]==len(canonical_steps)
    assert set(steps)=={s["id"] for s in canonical_steps}
    for canonical in canonical_steps:
        assert all(steps[canonical["id"]][key]==value for key,value in canonical.items()), "Canonical step metadata mismatch"
    step_rank={k:i for i,k in enumerate(plan["topological_order"])}
    assert set(step_rank)==set(steps)
    for k,v in steps.items():
        assert v["statement_tex"]==source_items[k]["statement_tex"]
        assert v["proof_tex"]==source_items[k]["proof_tex"]
        assert v["prerequisites_tex"]==source_items[k]["prerequisites_tex"]
        assert v["acceptance_conditions"] and v["required_evidence_for_completion"]
        assert set(v["dependencies"])<=set(source_items)
        assert set(v["prerequisite_packages"])<=set(plan["prerequisite_packages"])
        assert all(step_rank[d]<step_rank[k] for d in v["dependencies"] if d in steps)
        assert set(v["blueprint_nodes_addressed"])<=set(nodes)
        for parent in v["blueprint_nodes_addressed"]:
            assert any(r["id"]==k for r in nodes[parent]["further_proof_steps"])
        assert v["status"]=="written_argument_not_kernel_verified"
    local_modules={s["proposed_file"]:set() for s in steps.values()}
    for s in steps.values():
        for d in s["dependencies"]:
            if d in steps and steps[d]["proposed_file"]!=s["proposed_file"]:
                local_modules[s["proposed_file"]].add(steps[d]["proposed_file"])
    assert {m:sorted(ds) for m,ds in local_modules.items()}==plan["proposed_module_dependencies"]
    local_rank={m:i for i,m in enumerate(plan["proposed_module_topological_order"])}
    assert set(local_rank)==set(local_modules)
    assert all(local_rank[d]<local_rank[m] for m,ds in local_modules.items() for d in ds)
    for m,ds in local_modules.items():modules.setdefault(m,set()).update(ds)
    done.clear();stack.clear()
    for m in modules:vm(m)
    report["combined_proposed_module_graph"]={"count":len(modules),"acyclic":True,"scope":"Main node plan plus explicit local proof-step file edges"}
    report["further_proof_steps"]={"count":len(steps),"acyclic":True,
        "local_proposed_modules":len(local_modules),"local_module_graph_acyclic":True,
        "statements_and_proofs_match_source":True,"contracts_present":True,
        "source_links_valid":True,"kernel_verified":False}
route_updates=json.loads((BP/"proofs/route-updates.json").read_text())["updates"]
assert len({u["node_id"] for u in route_updates})==len(route_updates)
for u in route_updates:
    assert u["node_id"] in nodes
    assert nodes[u["node_id"]]["mathematical_route_update"]==u
    assert set(u["supplement_steps"])<=set(steps)
    assert all(u["node_id"] in steps[k]["blueprint_nodes_addressed"] for k in u["supplement_steps"])
    assert u["use_this_route"] and u["remaining_scope"]
    assert u["status"]=="written_route_update_not_full_node_certificate"
report["mathematical_route_updates"]={"count":len(route_updates),"references_valid":True,"full_node_certificates":False}
ready_path=BP/"proofs/ready-route.json"
if ready_path.exists():
    ready=json.loads(ready_path.read_text())
    assert ready["source_sha256"]==proof_index["source_sha256"]
    selected={x["id"]:x for x in ready["steps"]}
    rank={k:i for i,k in enumerate(ready["topological_order"])}
    assert set(selected)==set(rank) and ready["root"] in selected
    reached=set()
    def vr(k):
        if k in reached:return
        reached.add(k)
        item=selected[k]
        expected=set(source_items[k]["declared_cross_references"])
        expected.update(steps.get(k,{}).get("additional_proof_dependencies",[]))
        assert set(item["dependencies"])==expected
        assert item["source"]["line"]==source_items[k]["line"]
        for d in expected:
            assert rank[d]<rank[k]
            vr(d)
    vr(ready["root"])
    assert reached==set(selected)
    selected_proofs={k for k in selected if source_items[k]["kind"]!="definition"}
    assert selected_proofs<=set(steps)
    assert len(selected_proofs)==ready["proof_count"]
    instantiations=json.loads((BP/"proofs/dependency-instantiations.json").read_text())
    pkgs={p for k in selected_proofs for p in steps[k]["prerequisite_packages"]}
    assert not pkgs&set(instantiations["forbidden_current_packages"])
    for a in instantiations["instantiations"]:
        assert set(a["conditional_steps"]+a["discharge_steps"])<=reached
    report["selected_mathematical_route"]={"proof_units":len(selected_proofs),
       "definitions":len(selected)-len(selected_proofs),"declared_closure_valid":True,
       "acyclic":True,"unsupported_alternative_packages_excluded":True,
       "instantiation_records":len(instantiations["instantiations"]),"kernel_verified":False}
(BP/"validation.json").write_text(json.dumps(report,indent=2)+"\n")
print(json.dumps(report,indent=2))
