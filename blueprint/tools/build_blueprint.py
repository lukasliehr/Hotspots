#!/usr/bin/env python3
"""Generate the blueprint from the reviewed paper and explicit helper specifications.
This builds documents and metadata only. It does not create or verify Lean code.
"""
from pathlib import Path
import collections
import hashlib
import json
import re

ROOT = Path(__file__).resolve().parents[2]
BP = ROOT / "blueprint"
SOURCE = ROOT / "convex_hot_spots_sqrt_e_refactored.tex"

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def braced(s, start):
    assert s[start] == "{"
    depth = 1
    i = start + 1
    while depth:
        if s[i] == "{":
            depth += 1
        elif s[i] == "}":
            depth -= 1
        i += 1
    return s[start + 1:i - 1], i

def command_arg(s, name):
    m = re.search(r"\\" + name + r"\{", s)
    return braced(s, m.end() - 1)[0] if m else None

def remove_command(s, name):
    while True:
        m = re.search(r"\\" + name + r"\{", s)
        if not m:
            return s
        _, end = braced(s, m.end() - 1)
        s = s[:m.start()] + s[end:]

text = SOURCE.read_text()
envs = "definition|convention|target|inputresult|lemma|proposition|theorem|corollary"
pattern = re.compile(r"\\begin\{(" + envs + r")\}(?:\[(.*?)\])?(.*?)\\end\{\1\}", re.S)
matches = list(pattern.finditer(text))
nodes = {}
for m in matches:
    label = command_arg(m[3], "label")
    if not label:
        continue
    status = command_arg(m[3], "status")
    deps = (command_arg(m[3], "depends") or "").split(",")
    deps = [d.strip() for d in deps if d.strip()]
    rest = text[m.end():]
    proof = re.match(r"\s*\\begin\{proof\}(?:\[(.*?)\])?(.*?)\\end\{proof\}", rest, re.S)
    proof_text = proof[2].strip() if proof else ""
    after_proof = rest[proof.end():] if proof else rest
    obligation = command_arg(after_proof, "obligation") if re.match(r"\s*\\obligation\{", after_proof) else None
    statement = m[3]
    for cmd in ["label", "status", "depends"]:
        statement = remove_command(statement, cmd)
    section = re.findall(r"\\section\{([^}]+)\}", text[:m.start()])[-1]
    nodes[label] = {
        "id": label, "title": m[2] or label, "kind": m[1],
        "origin": "refactored-paper", "paper_status": status,
        "paper_dependencies": deps, "statement_tex": statement.strip(),
        "proof_plan_tex": proof_text, "verification_obligation": obligation,
        "source": {"path": SOURCE.name, "line": text.count("\n", 0, m.start()) + 1},
        "section": section,
    }

# Recover the paper's explicit proposed module assignment.
keys = list(nodes)
module_section = text.split(r"\section{Suggested split into Lean files}", 1)[1]
for filename, body in re.findall(r"\\named\{([^}]+\.lean)\}\s*&\s*(.*?)(?=\\\\)", module_section, re.S):
    ids = re.findall(r"\\ref\{([^}]+)\}", body)
    for a, b in re.findall(r"\\ref\{([^}]+)\}--\\ref\{([^}]+)\}", body):
        ids += keys[keys.index(a):keys.index(b) + 1]
    for label in ids:
        nodes[label]["proposed_file"] = "HotSpots/" + filename
nodes["target:main"]["proposed_file"] = "Showcase.lean"

# A literal a.e. classical derivative is insufficient (Cantor staircase).
# Keep the paper source unchanged; record this necessary hypothesis explicitly.
radial_original = "For the radial probability measure $\\beta_p$ and every function for\nwhich the right side is finite,"
radial_corrected = ("For the radial probability measure $\\beta_p$, let $g:(0,1]\\to\\R$ "
    "be locally absolutely continuous, with $g\\in L^2(\\beta_p)$ and "
    "$\\int_0^1 s^2|g'(s)|^2\\dd\\beta_p(s)<\\infty$. Then")
assert radial_original in nodes["lem:radial-poincare"]["statement_tex"]
nodes["lem:radial-poincare"]["statement_tex"] = nodes["lem:radial-poincare"]["statement_tex"].replace(radial_original, radial_corrected)
nodes["lem:radial-poincare"]["statement_correction"] = (
    "Require local absolute continuity and L2 membership; for Sobolev applications "
    "establish the corresponding representative theorem. See proofs/detailed_proofs.tex, "
    "lem:radial and rem:cantor. The original paper source is preserved.")

helpers = json.loads((BP / "helper-specs.json").read_text())
for h in helpers:
    assert h["id"] not in nodes
    nodes[h["id"]] = {
        **h, "origin": "blueprint-helper", "source": {"path": "blueprint/helper-specs.json"},
        "paper_dependencies": h.get("dependencies", []),
        "section": "Independent helpers and target bridges",
        "verification_obligation": h.get("verification_obligation"),
    }

proof_index_path = BP / "proofs/proof-index.json"
if proof_index_path.exists():
    proof_index = json.loads(proof_index_path.read_text())
    for key, refs in proof_index["blueprint_node_expansions"].items():
        assert key in nodes, key
        nodes[key]["detailed_proof_expansions"] = refs
        nodes[key]["expansion_status"] = "written_argument_not_kernel_verified; inspect_remaining_prerequisites"

# Local subdivisions refer to exact supplement statements and acceptance contracts.
step_plan_path = BP / "proofs/proof-step-plan.json"
if step_plan_path.exists():
    step_plan = json.loads(step_plan_path.read_text())
    assert step_plan["source_sha256"] == proof_index["source_sha256"]
    for step in step_plan["steps"]:
        for key in step["blueprint_nodes_addressed"]:
            assert key in nodes, key
            nodes[key].setdefault("further_proof_steps", []).append({
                "id": step["id"], "path": "blueprint/proofs/proof-step-plan.json",
                "status": "written_argument_not_kernel_verified"})

# Additional mathematical dependencies introduced by the decomposition.
extra_proof_deps = {
    "lem:clip": ["helper:clip-bounds", "helper:clip-lipschitz", "helper:clip-excess", "helper:clip-composition", "helper:clip-vector"],
    "lem:statistics": ["helper:empirical-derivatives", "helper:h-regularity"],
    "lem:terminal-cold": ["helper:terminal-statistic"],
    "lem:baseline": ["helper:baseline-root", "helper:baseline-ode"],
    "lem:barrel-geometry": ["helper:concave-barrel"],
    "lem:radial-energy": ["helper:energy-square"],
    "lem:trace-control": ["helper:radial-moment"],
    "lem:barrel-maxima": ["helper:maxima-stability", "bridge:extrema"],
    "thm:barrel": ["helper:quotient-limit"],
    "lem:time-selection": ["helper:time-choice"],
    "thm:assembly": ["helper:dimension-index", "helper:error-budget", "bridge:euclidean"],
    "target:main": ["thm:assembly", "cor:final-limit", "bridge:showcase", "bridge:extrema", "bridge:euclidean"],
}

# Definition/context dependencies required to STATE nodes, in addition to the
# paper's proof dependencies. These expose the signature objects explicitly.
statement_context = {
    "lem:gradient": ["def:domain", "def:heat"],
    "lem:comparison": ["def:domain"],
    "lem:strong-gap": ["def:domain"],
    "lem:coupling": ["def:heat"],
    "lem:clip": ["def:clip"], "lem:clip-flow": ["def:clip"],
    "lem:detector": ["def:clip"], "lem:statistics": ["def:statistics"],
    "lem:terminal-cold": ["def:statistics"],
    "lem:radial-regulator": ["def:clip", "def:heat"],
    "lem:boundary-ou": ["def:clip", "def:heat"],
    "lem:boundary-detector": ["def:statistics", "def:heat"],
}
for key in keys:
    if key.startswith(("lem:core-",)) or key in ["prop:core-eigenpair"]:
        statement_context[key] = ["def:core"]
    if key in ["lem:hot-paths", "lem:cold-persistence", "lem:cold-bound",
               "lem:ou-mixing", "lem:actual-hot", "lem:normalization-lower",
               "lem:normalization-upper", "prop:transverse-heat"]:
        statement_context[key] = ["def:core", "def:heat", "prop:core-eigenpair"]
    if key in ["lem:hot-paths", "lem:cold-persistence"]:
        statement_context[key] = ["def:core", "def:heat"]
    if key.startswith(("lem:wing-",)) or key in ["prop:wing-spectrum", "lem:heat-transfer",
        "lem:base-interior", "lem:base-lateral", "lem:base-terminal",
        "lem:base-denominator", "prop:weighted-limit"]:
        statement_context[key] = ["def:wings", "prop:core-eigenpair", "def:heat"]
    if key.startswith(("lem:barrel-", "lem:radial-", "lem:angular-", "lem:trace-")) or key in ["prop:barrel-spectrum"]:
        if key not in ["lem:radial-regulator"]:
            statement_context[key] = ["def:barrel"]
    if key in ["lem:outer-time", "lem:heat-residual", "lem:regularized-lift", "prop:barrel-heat"]:
        statement_context[key] = ["def:barrel-time"]
statement_context["lem:radial-poincare"] = []  # A scalar probability inequality.
statement_context["thm:finite-base"] = ["def:domain", "def:ratios", "def:times"]
statement_context["thm:barrel"] = ["def:barrel-base", "def:ratios"]
statement_context["thm:assembly"] = ["def:domain", "def:ratios"]
statement_context["cor:final-limit"] = ["def:ratios"]
for key in nodes:
    if key.startswith("helper:clip-") and key != "helper:clip-definition":
        statement_context[key] = ["helper:clip-definition"]
for key in ["helper:h-regularity", "helper:terminal-statistic"]:
    statement_context[key] = ["helper:clip-definition"]

for key, node in nodes.items():
    assert "proposed_file" in node, key
    original = node["paper_dependencies"]
    definitions = [d for d in original if nodes[d]["kind"] in ["definition", "convention"]]
    explicit = node.get("statement_dependencies", [])
    state = list(dict.fromkeys(explicit + definitions + statement_context.get(key, [])))
    proof = list(dict.fromkeys([d for d in original if d not in state] + extra_proof_deps.get(key, [])))
    if node["kind"] in ["definition", "convention"]:
        state = list(dict.fromkeys(state + proof))
        proof = []
    node["statement_dependencies"] = state
    node["proof_dependencies"] = proof
    node["dependencies"] = list(dict.fromkeys(state + proof))
    namespace = node["proposed_file"].removesuffix(".lean").replace("/", ".")
    base = key.split(":")[-1].replace("-", "_")
    if key == "target:main":
        node["proposed_declarations"] = ["HotSpots.main"]
        node["declaration_status"] = "exists_with_unfinished_proof"
    else:
        node.setdefault("proposed_declarations", [namespace + "." + base])
        node["declaration_status"] = "proposed_not_created"
    node["formal_proof_status"] = "not_verified_by_this_blueprint"
    node["contract"] = "blueprint/CONTRACTS.md"
    node["completion_evidence"] = None
    node["acceptance"] = [
        "Compile the exact stated type under the pinned Lean/Mathlib version.",
        "Preserve all pointwise/AE, sign, normalization, uniformity and parameter-order conditions.",
        "Check proof axioms and its dependency closure; no unfinished theorem or new analytic assumption.",
        "Record actual declarations and commands; document a blocked prerequisite instead of assuming it.",
    ]

# Broad paper nodes describe packages/context, not single magical declarations.
for key in ["def:domain", "def:heat", "def:ratios", "def:errors", "def:projection",
            "def:times", "def:barrel-base"]:
    nodes[key]["implementation_role"] = "split_context_or_definitions_do_not_assume_existence"
nodes["def:domain"]["existing_declarations"] = [
    "HotSpots.Space", "HotSpots.IsBoundedConvexDomain", "HotSpots.HasH1Gradient",
    "HotSpots.IsNeumannEigenfunction", "HotSpots.IsFirstNeumannEigenfunction",
    "HotSpots.IsSimpleFirstNeumannEigenfunction"]
nodes["def:ratios"]["existing_declarations"] = [
    "HotSpots.maxOn", "HotSpots.HS", "HotSpots.convexHotSpotsRatios", "HotSpots.C_cvx"]
for key in ["def:domain", "def:heat", "def:ratios", "def:errors", "def:times", "def:barrel-base"]:
    nodes[key]["proposed_declarations"] = []
    nodes[key]["declaration_status"] = "context_specification_reuse_existing_definitions_where_listed"
for key, node in nodes.items():
    if node["paper_status"] in ["A", "E"]:
        node["implementation_role"] = "unsupported_interface_not_an_axiom"

active = []
ordered = []
seen = set()
def visit(key):
    assert key in nodes, "Missing dependency " + key
    assert key not in active, "Dependency cycle: " + " -> ".join(active + [key])
    if key in seen:
        return
    active.append(key)
    for dep in nodes[key]["dependencies"]:
        visit(dep)
    active.pop()
    seen.add(key)
    ordered.append(key)
for key in nodes:
    visit(key)

for key in ordered:
    node = nodes[key]
    blockers = {key} if node["paper_status"] in ["A", "E"] else set()
    for dep in node["dependencies"]:
        blockers.update(nodes[dep]["known_unsupported_ancestors"])
    node["known_unsupported_ancestors"] = sorted(blockers)
    if blockers:
        node["work_status"] = "blocked_by_known_unsupported_interface"
    elif node["paper_status"] == "V":
        node["work_status"] = "mathematical_review_required"
    else:
        node["work_status"] = "candidate_for_api_check_and_formalization"
    if node["declaration_status"].startswith("context_specification") and not blockers:
        node["work_status"] = "context_specification_not_a_ready_theorem"

for directory in ["src/macros", "build", "web"]:
    (BP / directory).mkdir(parents=True, exist_ok=True)

def uses(ids):
    return r"\uses{" + ",".join(ids) + "}\n" if ids else ""

def metadata(node):
    proposed = ", ".join(node["proposed_declarations"])
    proposed_tex = (r"\named{" + proposed + "}" if proposed else
                    r"Context specification; see \texttt{CONTRACTS.md} and \texttt{REUSE.md}")
    return (r"\metabreak{\normalfont\noindent\textbf{Blueprint ID:} \texttt{" + node["id"] + "}. "
            + r"\textbf{Suggested file:} \named{" + node["proposed_file"] + "}."
            + "\n" + r"\par\noindent\textbf{Suggested declaration/group:} "
            + proposed_tex + ".\n"
            + r"\par\noindent\textbf{Implementation status:} "
            + node["work_status"].replace("_", " ") + ".\\par}\n")

# Build the main mathematical text without the paper's handoff and module appendix.
body = text[text.index(r"\section{Objects,"):text.index(r"\section{Handoff notes")]
body = body.replace(radial_original, radial_corrected)
body = body.replace(r"\depends", r"\paperdeps")
for m in reversed(list(pattern.finditer(body))):
    label = command_arg(m[3], "label")
    node = nodes[label]
    inner = remove_command(m[3], "paperdeps")
    inject = uses(node["statement_dependencies"]) + metadata(node)
    if node["known_unsupported_ancestors"] or node["paper_status"] == "V" or node["work_status"] == "context_specification_not_a_ready_theorem":
        inject += "\\notready\n"
    if label == "target:main":
        inject += "\\lean{HotSpots.main}\n"
    inner = inner.replace(r"\label{" + label + "}", r"\label{" + label + "}" + "\n" + inject, 1)
    new = r"\begin{" + m[1] + "}" + ("[" + m[2] + "]" if m[2] else "") + inner + r"\end{" + m[1] + "}"
    after = body[m.end():]
    immediate = re.match(r"(\s*\\begin\{proof\}(?:\[[^\]]*\])?)", after)
    if immediate:
        pos = immediate.end()
        after = after[:pos] + "\n" + uses(node["proof_dependencies"]) + after[pos:]
    elif node["proof_dependencies"]:
        after = "\n\\begin{proof}[Proof obligation]\n" + uses(node["proof_dependencies"]) + (
            "Assemble the stated dependencies and discharge the target bridges; "
            "this is an uncompleted proof obligation.\n\\end{proof}\n") + after
    body = body[:m.start()] + new + after

body = body.replace(r"Input~\ref", r"Input~\ref")  # Keep original mathematical references.
body = body.replace(r"\tag{R}\label{eq:ratio}", "% The surrounding definition is the graph node.")
body = body.replace(
    "Those nodes, rather than this statement-only target, are the proof roots.",
    "The target node combines those two results with the explicit Showcase bridges.")
body += r"""
\begin{thebibliography}{9}
\bibitem{DDP} J. de Dios Pont, \emph{Convex sets can have interior hot spots},
arXiv:2412.06344v1 (2024). \url{https://arxiv.org/abs/2412.06344v1}.
\bibitem{DDHT} J. de Dios Pont, A. W. Hsu, M. A. Taylor,
\emph{Sharp bounds on the failure of the hot spots conjecture},
arXiv:2508.16321v1 (2025). \url{https://arxiv.org/abs/2508.16321v1}.
\end{thebibliography}
"""
(BP / "src/content.tex").write_text("% Generated from the refactored paper and helper specifications.\n"
    "% Do not treat C, A, V or E as a Lean completion marker.\n" + body)

helper_tex = [r"\section{Independent helper lemmas and target bridges}",
    "These nodes split reusable calculations away from analytic existence. "
    "Every proposed name is unimplemented unless separately recorded. "
    "The bridge statements preserve the existing Showcase predicates."]
for h in helpers:
    node = nodes[h["id"]]
    env = node["kind"]
    helper_tex += [r"\begin{" + env + "}[" + node["title"] + "]",
                  r"\label{" + node["id"] + "}", uses(node["statement_dependencies"]),
                  r"\status{" + node["paper_status"] + "}", metadata(node)]
    if node["known_unsupported_ancestors"] or node["paper_status"] == "V":
        helper_tex.append(r"\notready")
    helper_tex += [node["statement_tex"], r"\end{" + env + "}"]
    if node.get("proof_plan_tex"):
        helper_tex += [r"\begin{proof}[Proof route]", uses(node["proof_dependencies"]),
                      node["proof_plan_tex"], r"\end{proof}"]
(BP / "src/helpers.tex").write_text("\n".join(helper_tex) + "\n")

# Shared macros are kept compatible with both LaTeX and plasTeX.
common = text[text.index(r"\newtheorem{theorem}"):text.index(r"\title{")]
common = re.sub(r"\\newcommand\{\\depends\}.*?\\newcommand\{\\obligation\}", r"\\newcommand{\\obligation}", common, flags=re.S)
common = re.sub(r"\\newcommand\{\\depitem\}[^\n]*\n", "", common)
(BP / "src/macros/common.tex").write_text(common)
(BP / "src/macros/print.tex").write_text(r"""
\newcommand{\metabreak}{\leavevmode\par}
\newcommand{\lean}[1]{}
\newcommand{\leanok}{}
\newcommand{\notready}{}
\newcommand{\mathlibok}{}
\newcommand{\discussion}[1]{}
\ExplSyntaxOn
\NewDocumentCommand{\uses}{m}{\clist_map_inline:nn{#1}{\vphantom{\ref{##1}}}\ignorespaces}
\NewDocumentCommand{\proves}{m}{\clist_map_inline:nn{#1}{\vphantom{\ref{##1}}}\ignorespaces}
\ExplSyntaxOff
""")
(BP / "src/macros/web.tex").write_text("% Web-specific macros; blueprint commands come from the plugin.\n" + r"\newcommand{\metabreak}{\par}" + "\n")
intro = r"""
\section*{Reading and implementation contract}
This prepares the mathematical proof path for the unchanged theorem
\texttt{HotSpots.main} in \texttt{Showcase.lean}.
The complete written mathematical route is now supplied in the proof
supplement; use \texttt{READY\_ROUTE.md} for its selected dependency order.
The current stage is mathematical preparation only. Lean implementation
and scaffolding are deferred to a later stage.
Read \texttt{AGENT\_PROMPT.md}, \texttt{CONTRACTS.md}, \texttt{READINESS\_AUDIT.md}
and \texttt{tasks.json} before beginning an automatic formalization.
The no-new-mathematical-infrastructure constraint remains in force.
Detailed proof expansions are in \texttt{proofs/detailed\_proofs.tex}.
Their index and scope are in \texttt{PROOF\_EXPANSIONS.md}.
Read \texttt{CURRENT\_PROOF\_PATH.md} for later route updates and the
scope of the later replacements. The original graph below retains its
historical input packages; unused stochastic and Poisson alternatives
are not dependencies of the current route. Written preparation does not
certify a Lean proof: the original final proof remains unfinished.

Statuses: D is a definition/context, C is a supplied local argument
conditional on dependencies, A is an unproved analytic input, V is a
construction estimate requiring mathematical verification, E is an external
research result, and T is the final target. None means a verified Lean proof.
Suggested declaration names are proposals; only the existing final target
is registered with a Lean-name link. There are no formal-completion markers.
Dependencies inside statements describe signature/context needs;
dependencies inside proofs describe proof prerequisites. The helper
nodes are intentionally independent of the analytic packages where possible.

The original paper labels remain stable, although adding a helper section
changes the printed numbering. The mathematical source is
\texttt{convex\_hot\_spots\_sqrt\_e\_refactored.tex}.
"""
(BP / "src/introduction.tex").write_text(intro)
for mode in ["web", "print"]:
    packages = r"\usepackage{amsmath,amssymb,amsthm,hyperref}"
    if mode == "web":
        packages += "\n" + r"\usepackage[dep_graph,thms=definition+convention+target+inputresult+lemma+proposition+theorem+corollary]{blueprint}"
        packages += "\n" + r"\dochome{../lean-source}"
    else:
        packages += "\n" + r"\usepackage[T1]{fontenc}" + "\n" + r"\usepackage{lmodern,microtype,xurl}"
        packages += "\n" + r"\usepackage[a4paper,margin=26mm]{geometry}"
        packages += "\n" + r"\setlength{\emergencystretch}{3em}"
    entry = (r"\documentclass[11pt,a4paper]{article}" + "\n" + packages + "\n"
        + r"\input{macros/common}" + "\n" + r"\input{macros/" + mode + "}\n"
        + r"\title{Convex hot spots: formalization blueprint}" + "\n"
        + r"\author{}" + "\n" + r"\date{7 September 2026}" + "\n"
        + r"\begin{document}" + "\n" + r"\maketitle" + "\n"
        + r"\input{introduction}" + "\n" + r"\tableofcontents" + "\n"
        + r"\input{helpers}" + "\n" + r"\input{content}" + "\n"
        + r"\end{document}" + "\n")
    (BP / "src" / (mode + ".tex")).write_text(entry)
(BP / "src/plastex.cfg").write_text("""[general]
renderer=HTML5
copy-theme-extras=yes
plugins=plastexdepgraph leanblueprint

[document]
toc-depth=2
toc-non-files=True

[files]
directory=../web/
split-level=1

[html5]
localtoc-level=1
mathjax-dollars=False

[images]
imager=pdftoppm
vector-imager=dvisvgm
""")
(BP / "lean-source/find").mkdir(parents=True, exist_ok=True)
(BP / "lean-source/find/index.html").write_text("""<!doctype html>
<html lang="en"><meta charset="utf-8"><title>HotSpots.main — existing statement</title>
<style>body{max-width:760px;margin:60px auto;padding:24px;font:18px/1.65 system-ui;color:#172033}code{background:#eef2f7;padding:3px 6px}</style>
<h1>HotSpots.main</h1>
<p>This declaration already exists in the project file <code>Showcase.lean</code>.
Its proof is unfinished. This page records the declaration's identity; it does not
certify a formal proof or pretend to be generated Lean API documentation.</p>
<p>The target combines eventual convex examples with simple first Neumann eigenvalue
and signed ratio approaching √e, and convergence of the supremal convex ratios to √e.</p>
<p>Inspect the exact type in the unchanged project source and the contracts in this
blueprint. Future real doc-gen documentation can replace this local declaration landing page.</p>
<p><a href="../../web/index.html">Return to the blueprint</a></p></html>
""")

route_updates = json.loads((BP / "proofs/route-updates.json").read_text())
for update in route_updates["updates"]:
    assert update["node_id"] in nodes
    nodes[update["node_id"]]["mathematical_route_update"] = update

payload = {"schema_version": 1, "source_sha256": digest(SOURCE),
    "target": "HotSpots.main", "topological_order": ordered,
    "notes": "Human mathematical plan, not a Lean-derived or kernel-verified dependency graph.",
    "nodes": list(nodes.values())}
(BP / "tasks.json").write_text(json.dumps(payload, indent=2) + "\n")
task_md = ["# Proof-task index", "",
    "Each node has its complete statement and proof route in the TeX and tasks.json. "
    "The ordering below is topological for the declared dependency graph; it is not a "
    "promise that blocked prerequisites are available. Proposed names are not Lean declarations.", ""]
for key in ordered:
    n = nodes[key]
    task_md += ["## " + key + " — " + n["title"], "",
        "- Proposed file: " + n["proposed_file"],
        "- Proposed declaration/group: " + (", ".join(n["proposed_declarations"]) or "context specification; see CONTRACTS.md and REUSE.md"),
        "- Status: " + n["work_status"] + "; paper status " + n["paper_status"],
        "- Statement dependencies: " + (", ".join(n["statement_dependencies"]) or "none"),
        "- Proof dependencies: " + (", ".join(n["proof_dependencies"]) or "none"),
        "- Known unsupported prerequisites: " + (", ".join(n["known_unsupported_ancestors"]) or "none identified in the declared graph"),
        "- Statement location: src/helpers.tex" if n["origin"] == "blueprint-helper" else "- Statement location: src/content.tex; original source line " + str(n["source"]["line"]),
        "- Acceptance: compile the matching type, inspect axioms/dependencies, preserve CONTRACTS.md, record evidence.", ""]
    if n.get("verification_obligation"):
        task_md += ["Remaining mathematical obligation: " + n["verification_obligation"], ""]
(BP / "TASKS.md").write_text("\n".join(task_md))

modules = {}
for n in nodes.values():
    entry = modules.setdefault(n["proposed_file"], {"nodes": [], "imports": set()})
    entry["nodes"].append(n["id"])
    entry["imports"].update(nodes[d]["proposed_file"] for d in n["dependencies"]
                            if nodes[d]["proposed_file"] != n["proposed_file"])
module_order = []
def order_module(name):
    if name in module_order:
        return
    for dep in sorted(modules[name]["imports"]):
        order_module(dep)
    module_order.append(name)
for name in sorted(modules):
    order_module(name)
file_md = ["# Suggested Lean file split", "",
    "This is a proposed import order, not a scaffold. These files have not been created. "
    "Each dependency below is a proposed project import; exact Mathlib imports must be checked during implementation.", "",
    "Foundation and external-result paths designate unresolved obligations. They are not authorization to build "
    "new general theory or install assumptions. Implement them only if the required mathematics can be derived "
    "within the user's existing-Mathlib constraint.", "",
    "Move the existing reusable definitions out of Showcase before supporting modules use them, preserving "
    "their names and types. Move reusable StatementAudit proofs similarly; neither supporting layer should "
    "import the final Showcase. See README.md for the import-cycle constraint.", ""]
for name in module_order:
    entry = modules[name]
    file_md += ["## " + name, "",
        "- Nodes: " + ", ".join(entry["nodes"]),
        "- Project dependencies: " + (", ".join(sorted(entry["imports"])) or "none"), ""]
(BP / "FILES.md").write_text("\n".join(file_md))

block = ["# Historical blockers and verification obligations", "",
    "The current mathematical preparation is complete; read READY_ROUTE.md and READINESS_AUDIT.md first. "
    "The original broad input statements below are preserved as historical obligations. "
    "Their required specializations are now explicitly constructed or replaced in the selected analytic route. "
    "Unproved stochastic and optional Poisson alternatives are excluded from that route. No Lean completion is claimed.", "",
    "These entries are explicit proof obligations, not assumed facts. "
    "Under the no-new-infrastructure constraint, search for an exact existing result "
    "before doing dependent implementation. A new general analytic library is outside scope. These entries retain the original obligation text; the later supplement links record subsequent mathematical progress, with explicit remaining prerequisites.", ""]
for key in ordered:
    n = nodes[key]
    if n["paper_status"] in ["A", "V", "E"]:
        block += ["## " + key + " — " + n["title"], "",
            "Status: " + n["paper_status"] + ". Proposed location: " + n["proposed_file"] + ".", "",
            n.get("verification_obligation") or n["statement_tex"], ""]
        if n.get("detailed_proof_expansions"):
            labels = [e["supplement_label"] for e in n["detailed_proof_expansions"]]
            block += ["Later detailed arguments: " + ", ".join("`" + label + "`" for label in labels)
                + ". See [the proof supplement](proofs/detailed_proofs.tex) and its explicit prerequisites; these are not formal-completion markers.", ""]
block += ["## Evidence and limits", "",
    "Pinned Mathlib: db584cd6d46c92f209a44c0f1c829460d327499d; Lean 4.33.0. "
    "The earlier audit compiled 28 positive API checks and inspected the pinned source. "
    "Upstream 80cbd0498ab39e21d24d6730b3f932cec672a702 was source-inspected, not built. "
    "See ../verification/tex-proof-audit/findings.md and dependency-ledger.csv. "
    "The blueprint build does not repeat or expand those Lean library checks.", "",
    "Generic compact self-adjoint spectral theory, Gaussian MGFs, ODE uniqueness, "
    "and whole-space Sobolev results do exist. They do not themselves provide "
    "the missing domain Neumann, trace, reflected stochastic, or weak-transport interfaces."]
block += ["", "## Later local reductions", "",
    "Read PROOF_EXPANSIONS.md and AUTOFORMALIZATION_STEPS.md for the current local proofs. "
    "The interval, conditional-kernel, coupling and ball-characteristic deductions now have longer arguments. "
    "MATHLIB_LOCAL_ANALYSIS.md records their focused source checks. "
    "MATHLIB_SPHERICAL_REDUCTION.md records the existing polar-coordinate measure theorem and Gaussian APIs. "
    "The exact spherical gap, angular projection, angular exclusion and radial-coordinate density passage "
    "are now proved in the supplement relative to their explicitly named prerequisites. "
    "MATHLIB_WEAK_FORM_REDUCTION.md records the exact weak-gradient graph, Riesz resolvent and compact spectral construction. "
    "The earlier interval spectral prerequisite is now discharged mathematically by the explicit interval compactness and realization proofs. "
    "MATHLIB_CONVEX_DOMAIN_REDUCTION.md now supplies convex smooth density/compactness, truncations, cylinder endpoint traces and a.e. heat order. "
    "The core mixed eigenvalue comparison now uses those constructions and a nonnegative ground state. "
    "MATHLIB_BOUNDARY_REDUCTION.md supplies parameterized barrel traces, the mixed gap/comparison, cylinder parity and a.e. lowest-ground-state simplicity. "
    "MATHLIB_MARGINAL_REDUCTION.md supplies the actual core marginal/variance bounds, cutoff, convexity, exceptional mass and a.e. core spectral separation. "
    "The original general sharp marginal-gap edge is replaced for this application by the specific Gaussian-ball proof; read CURRENT_PROOF_PATH.md. "
    "MATHLIB_WING_REDUCTION.md supplies the compact-minimum extension, actual weak wing comparison and mass-energy spectral confinement. "
    "Eigenvalue convergence and eventual wing simplicity/oddness no longer require a pointwise gradient estimate, but uniform convergence still does. "
    "MATHLIB_NASH_REDUCTION.md supplies essential heat/eigenfunction bounds and the exact representative/uniform-limit bridges under gradient bounds. "
    "MATHLIB_POINTWISE_REDUCTION.md proves interior positivity under continuity and the odd maximum normalization under a finite gradient bound. "
    "MATHLIB_HEAT_APPROXIMATION.md supplies noncircular full-Neumann domain/weight heat convergence, explicit smooth convex approximations, direct comparison and the smooth Bernstein calculation. "
    "The actual sharp gradient theorem still requires its explicitly stated smooth-heat realization premise; diffusion identification also remains unresolved. "
    "MATHLIB_RATIO_BASICS.md now proves positive signed frontier maxima and nonempty ratio sets in every positive dimension, using the closure continuity already required in Showcase. "
    "MATHLIB_UPPER_REDUCTION.md supplies the actual weak majorant, elementary volume eigenvalue estimate, ball coercivity, polynomial iteration, exponential barrier and scalar asymptotics. "
    "Its eventual upper-bound reduction still needs the explicitly stated Poisson superlevel comparison (P); that premise is unproved and may not become an axiom. "
    "MATHLIB_GAUSSIAN_UPPER.md subsequently proves the actual Gaussian domination, one-time heat concentration, finite heat-integral bound and required eventual upper estimate. "
    "The earlier Poisson premise is now an optional unused alternative; it is not a blocker for the exact main upper conclusion. "
    "Pointwise boundary/heat estimates and reflected stochastic constructions "
    "remain substantial unresolved interfaces. No new Lean implementation or proof status is implied."]
(BP / "BLOCKERS.md").write_text("\n".join(block) + "\n")

dot = ['digraph Blueprint {', 'rankdir=LR;', 'node [shape=box, fontsize=9];']
for key, n in nodes.items():
    color = "#ffdda0" if n["known_unsupported_ancestors"] else "#dbeafe"
    dot.append(json.dumps(key) + ' [label=' + json.dumps(key) + ', style=filled, fillcolor="' + color + '"];')
    for dep in n["statement_dependencies"]:
        dot.append(json.dumps(dep) + " -> " + json.dumps(key) + ' [color="#64748b", style=dashed];')
    for dep in n["proof_dependencies"]:
        dot.append(json.dumps(dep) + " -> " + json.dumps(key) + ' [color="#1d4ed8"];')
dot.append("}")
(BP / "dependencies.dot").write_text("\n".join(dot) + "\n")

manifest = {
    "created": "2026-09-07", "target": "HotSpots.main",
    "lean_toolchain": (ROOT / "lean-toolchain").read_text().strip(),
    "mathlib_commit": "db584cd6d46c92f209a44c0f1c829460d327499d",
    "leanblueprint_version": "0.0.20",
    "no_lean_files_created": True,
    "source_hashes": {name: digest(ROOT / name) for name in [
        SOURCE.name, "convex_hot_spots_sqrt_e.tex", "Showcase.lean", "lakefile.toml",
        "lake-manifest.json", "lean-toolchain", "verification/StatementAudit.lean"]},
    "node_count": len(nodes), "paper_node_count": len(keys), "helper_node_count": len(helpers),
    "declared_graph_acyclic": True,
    "completion_marker_count": 0,
    "work_status_counts": dict(collections.Counter(n["work_status"] for n in nodes.values())),
    "tooling_reference": "https://github.com/PatrickMassot/leanblueprint#editing-the-blueprint",
}
(BP / "manifest.json").write_text(json.dumps(manifest, indent=2) + "\n")
print(json.dumps({k:manifest[k] for k in ["node_count","paper_node_count","helper_node_count","work_status_counts"]},indent=2))
