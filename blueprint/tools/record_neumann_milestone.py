#!/usr/bin/env python3
"""Update authored route/status records after the Neumann regularity review."""
from pathlib import Path
import json,re
bp=Path(__file__).resolve().parents[1]
if (bp/"proofs/ready-route.json").exists():
    raise SystemExit("Historical milestone script: use the five documented regeneration commands instead.")
index=json.loads((bp/'proofs/proof-index.json').read_text())
new_start='lem:local-weak-difference-quotients'
labels=[x['supplement_label'] for x in index['statements']]
new=set(labels[labels.index(new_start):])
p=bp/'proofs/route-updates.json'; routes=json.loads(p.read_text()); by={u['node_id']:u for u in routes['updates']}
notes={
'input:sobolev':('The later local weak-array, finite reflection and high-order embedding proofs supply the smooth-domain heat application. The actual barrel outer-zero trace kernel now extends by zero with both weak gradients to a fixed cylinder.','The constructions apply to the stated charts and actual trace kernels. No arbitrary mixed-boundary regularity or general surface-trace package is claimed.'),
'input:heat':('The actual smooth-domain Neumann heat realization is now constructed from local weak tests and finite spectral sums. This discharges the sharp full-Neumann gradient estimate. A quadratic moment inequality gives closure strong continuity; splitting off a positive smoothing step gives all positive-time derivatives in C(closure D). The weak barrel heat residual is supplied separately.','Reflected/killed process realization and identification remain obligations. No classical corner normal derivative or arbitrary mixed-boundary regularity theorem is asserted.'),
'lem:gradient':('The local finite-order regularity theorem supplies the actual C4 representative used by Bernstein. The existing inner-domain then weight limits now give the full sharp gradient estimate and Lip(u)<=sqrt(e lambda) norm(u)_infinity without a missing realization premise.','The mathematical gradient conclusion is supplied. Its later applications must retain the actual full Neumann form and convex Lipschitz potential hypotheses; no general mixed-boundary gradient theorem is inferred.'),
'bridge:extrema':('The gradient bound now supplies actual continuous representatives for the constructed core, wing and barrel eigenfunctions. The core/wing signed maximum normalizations and fixed-core uniform convergence are supplied; the barrel trace and both maxima limits are supplied for a fixed admissible finite base.','The finite weighted base with the desired hot/cold heat ratio and final target dependency closure remain to be completed.'),
'prop:core-eigenpair':('The later actual gradient theorem and core-wing application now discharge the pointwise representative, strict interior positive-half orientation and signed maximum-one normalization for the actual core spectral state.','The normalized core eigenpair is supplied. The later hot/cold heat estimates and their dimension-uniform probabilistic or replacement arguments remain separate.'),
'prop:wing-spectrum':('The dimension-independent relative gradient bound and existing wing absorption estimate bound full probability-L2-normalized suprema and Lipschitz constants. The actual signed core L2 limit upgrades uniformly; full maxima converge before positive normalization.','Uniform precompactness on the full fixed cylinder is supplied. Identification of its wing profile and the hot/cold boundary heat application still require their remaining arguments.'),
'lem:wing-sup':('The actual full Neumann gradient estimate now supplies the ell-independent relative Lipschitz premise in prop:wing-bound; its proved barrier and absorption give the required wing supremum bound.','The wing supremum estimate is supplied for the fixed n,m and sufficiently large ell. It does not itself identify the limiting wing transport profile.'),
'lem:trace-control':('The actual dimension-independent eigenfunction gradient bound and radial barrier give Lip(q_p)<=C Q_p. Averaging the pointwise radial Lipschitz error gives norm(q_p-gbar_p)_infinity<=C Q_p/sqrt(p), using integral(1-s)d beta_p=1/(p+1).','The stated uniform trace control is supplied for the actual barrels with fixed finite base. The finite base heat-ratio construction remains separate.'),
'lem:trace-limit':('The new uniform trace-average estimate, bounded L2 averages and a normalized compactness contradiction bound Q_p. The oriented spectral average limit then gives uniform convergence of the outer trace.','The actual trace limit is supplied for a fixed admissible base; this does not construct that base with the desired heat ratio.'),
'lem:heat-residual':('Extend actual outer-zero test pairs by zero to the fixed cylinder and apply the full-test ordinary base heat identity fiberwise. Radial differentiation cancels the first time derivative and gives the exact residual with bounded positive-time second derivative.','The regularized residual is supplied in the exact weak test space. Keep the epsilon-dependent constants fixed before taking p to infinity.'),
'lem:regularized-lift':('The actual regularized heat composition is a full graph pair with the continuous outer trace. Its exact weak residual and the already constructed mixed comparison apply on nonsmooth bases without a classical vertical normal derivative.','The regularized lift is supplied for a fixed finite base. Take p to infinity before sending epsilon to zero.'),
'prop:barrel-heat':('The actual gradient and trace estimates, the new weak residual and closure strong continuity discharge every heat-regularity premise in the existing p-then-epsilon comparison.','The barrel heat lift is supplied given an actual admissible finite weighted base. The desired finite base remains to be constructed.'),
'lem:barrel-maxima':('Use the supplied uniform barrel heat lift on the fixed pullback, radiality and both boundary components. The full and boundary signed maxima converge, with positive normalization and a limiting denominator at least one.','The signed maxima passage is supplied for a fixed admissible base; final finite-error assembly still depends on the finite weighted-base construction.'),
 'thm:barrel':('The actual barrel spectral, uniform trace, weak heat-residual and signed maxima arguments now give the finite barrel interface for every sufficiently large p, given a fixed admissible finite weighted base.','The lower main conclusion still requires a finite base with the hot/cold heat-ratio estimate and the final dimension/error application.'),
'lem:ou-mixing':('A two-point maximum argument proves Lipschitz contraction with rate 2 for the actual weighted Neumann heat on the Gaussian ball. One unit of sharp gradient smoothing and its diameter give the required C sqrt(n) exp(-2t) bound; invariance is self-adjointness plus preservation of one.','The analytic mixing estimate is supplied. Existence and stationarity of a reflected OU path are not consequences until a process realization is constructed and identified.'),
'lem:product-projection':('The required analytic transverse mixing bound is now supplied for the actual Gaussian-ball semigroup; the earlier reaction-factor operator decomposition can use that bound.','The exact product operator instantiation and its use in the actual killed-process comparison still require dependency/application closure; no process identification is inferred.')}
for item in index['statements']:
 if item['supplement_label'] not in new:continue
 for node in item['blueprint_nodes']:
  if node not in by:
   u={'node_id':node,'supplement_steps':[],'use_this_route':'','remaining_scope':'','status':'written_route_update_not_full_node_certificate'}
   routes['updates'].append(u);by[node]=u
  if item['supplement_label'] not in by[node]['supplement_steps']:by[node]['supplement_steps'].append(item['supplement_label'])
for node,(route,remaining) in notes.items():
 if node in by:
  by[node]['use_this_route']=route
  by[node]['remaining_scope']=remaining
for node in ['input:spectral','lem:weight-stability']:
 if node in by:
  by[node]['use_this_route']+=' The later actual Neumann regularity theorem now supplies the full-gradient and closure-continuity premises; see MATHLIB_NEUMANN_REGULARITY.md.'
  by[node]['remaining_scope']='Audit the specific application and its uniform constants against the supplied gradient and heat theorems. General mixed boundary regularity and stochastic identification are not supplied.'
p.write_text(json.dumps(routes,indent=2)+'\n')
lines=['# Current proof routes and remaining node obligations','','The current stage is mathematical proof preparation only. The upper Gaussian route and the later actual Neumann regularity route have written proofs. The latter supplies the full gradient bound, closure heat continuity, uniform core/wing bounds, the finite barrel heat/maxima interface and analytic OU mixing. The finite weighted base\'s hot/cold construction and its remaining process/identification dependencies are not yet complete. Read MATHLIB_NEUMANN_REGULARITY.md for the latest scope; historical audits remain provenance.','']
for u in routes['updates']:
 lines += ['## '+u['node_id'],'',u['use_this_route'],'','Detailed proof units: '+', '.join('`'+x+'`' for x in u['supplement_steps'])+'.','',u['remaining_scope'],'']
(bp/'CURRENT_PROOF_PATH.md').write_text('\n'.join(lines))
# Update current statements in the editable supplement; preserve old arguments.
p=bp/'proofs/detailed_proofs.tex'; t=p.read_text()
t=t.replace('realization premise. That premise, further boundary\nregularity and reflected diffusion remain unresolved.', 'realization premise. The later local weak-test and finite spectral-sum\nconstruction now supplies that premise and the resulting gradient, closure\nheat continuity, core/wing bounds and barrel heat/maxima conclusions.\nReflected diffusion and the finite base hot/cold estimates remain unresolved.')
a=t.index('\\section{Remaining obligations}'); b=t.index('\\section{Suggested Lean file split',a)
t=t[:a]+r'''\section{Remaining obligations}
The direct Gaussian upper estimate and the later actual Neumann regularity
route are supplied as written mathematical proofs. In particular the
finite $C^4$ realization needed by Bernstein, the actual sharp gradient
bound, closure strong continuity, positive-time time derivatives, the
core/wing uniform bounds and normalizations, the barrel heat lift and
signed maxima, and the analytic transverse OU mixing estimate no longer
have the former regularity prerequisites.

The principal outstanding work is the actual finite weighted-base
construction with the required hot/cold heat ratio. The reflected/killed
process constructions, stochastic-calculus inputs, stationary path estimates
and their identification with the analytic semigroups remain unresolved
where the current route uses them. A complete deterministic replacement
would also suffice, but an abstract process assumption would not.
The uniform wing profile and its finite-error heat application must be
identified using the available compactness and weak transport results.
Finally every dependency and parameter choice must be checked through the
actual lower witnesses in every sufficiently large dimension and the
unchanged final signed-ratio limit. The finite barrel theorem is now
supplied for an actual admissible base; it does not provide that base.

The earlier smooth-heat and Poisson alternatives remain in the supplement
as provenance and conditional deductions. Use the actual finite-order
Neumann realization and Gaussian upper route for the current main theorem.
No arbitrary mixed-boundary regularity, classical corner normal derivative,
general surface-trace theorem, infinite-order extension theorem or
stochastic process has been silently added. Written proofs and document
checks are not kernel-verification evidence; Lean implementation remains
deferred.

'''+t[b:]
p.write_text(t)
print('Recorded current route obligations.')
