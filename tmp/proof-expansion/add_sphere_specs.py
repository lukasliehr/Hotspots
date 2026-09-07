from pathlib import Path
import json
bp=Path('blueprint')
p=bp/'proofs/expansion-specs.json';spec=json.loads(p.read_text())
local='candidate_for_existing_api_composition; not_typechecked'
conditional='conditional_local_argument; named_foundations_still_required'
def add(k,file,mode,deps,packages,conditions):
 assert k not in {x['id'] for x in spec['steps']}
 spec['steps'].append(dict(id=k,proposed_file='HotSpots/'+file+'.lean',readiness=mode,
  additional_proof_dependencies=deps,prerequisite_packages=packages,acceptance_conditions=conditions,
  status='written_argument_not_kernel_verified'))
spec['prerequisite_packages']['gaussian-calculus']='Existing finite-dimensional standard Gaussian/product measures, scalar densities and moments, linear-isometry invariance, finite-dimensional calculus and dominated integration. The variance inequality itself is proved in the supplement, not assumed as a missing spectral theorem.'
spec['prerequisite_packages']['polar-measure']='Pinned Mathlib Measure.toSphere, its positive finite total mass and measurePreserving_homeomorphUnitSphereProd. Normalize by p times the unit-ball volume and use volumeIoiPow(p-1). Check subtype comap, zero exceptional set and product-factor order.'
add('lem:gaussian-ibp-rotation','Foundations/SphereGap',local,[],['basic-analysis','gaussian-calculus'],[
 'Use the ordinary Euclidean norm, including on the block space of dimension 2p; do not use the default product sup norm.',
 'Prove vanishing finite-interval Gaussian boundary terms and absolute integrability before Fubini.',
 'Prove the Gaussian rotation marginal and E(norm(X)^2)=p from the actual product Gaussian law.'])
add('lem:gaussian-poincare-smooth','Foundations/SphereGap',local,[],['basic-analysis','gaussian-calculus'],[
 'State bounded first and second derivatives, so the covariance derivative and both integration-by-parts steps have polynomial dominators.',
 'Record both Hessian terms and their exact cancellation.',
 'Use equality of marginal laws and Cauchy-Schwarz, without assuming X and U_t independent.',
 'Integrate sin(t) on [0,pi/2] to retain the exact constant one.'])
add('lem:gaussian-poincare-lipschitz','Foundations/SphereGap',local,[],['basic-analysis','local-lipschitz-calculus','gaussian-calculus'],[
 'Each mollification has bounded second derivative for fixed positive scale and gradient bounded by the same Lipschitz constant.',
 'Prove convergence of mollified derivatives at differentiability points from the first-order remainder; uniform function convergence alone is insufficient.',
 'Use absolute continuity of the Gaussian law to transfer the Lebesgue null set, then dominated convergence for the energies.'])
add('lem:polar-probability','Foundations/SphereGap',local,['lem:gaussian-ibp-rotation'],['basic-analysis','polar-measure','gaussian-calculus'],[
 'Normalize the existing sphere measure by its positive finite mass, p times unit-ball volume.',
 'Use the actual theorem exponent p-1 and its sphere-first product order.',
 'Remove only the null origin and explicitly handle its arbitrary direction value.',
 'Derive radial-direction independence by weighting the polar product with the radial Gaussian density.'])
add('lem:sphere-homogeneous','Foundations/SphereGap',local,[],['basic-analysis'],[
 'Define the tangent gradient by Euclidean orthogonal projection and prove independence of the ambient extension.',
 'Prove the homogeneous extension is globally Lipschitz, including at the origin.',
 'Compute the derivative of normalization away from zero and the orthogonal squared-gradient decomposition.'])
add('prop:sphere-gap-explicit','Foundations/SphereGap',local,[],['basic-analysis','gaussian-calculus','polar-measure'],[
 'Subtract the spherical mean before applying the homogeneous extension.',
 'Use radial independence for the zero Gaussian mean and the factor p in its squared L2 norm.',
 'Use the degree-one extension, not the degree-zero extension which gives a different constant.',
 'Require p>=2 before dividing by p-1; state the smooth class and let the actual domain density argument handle general H1.'])
add('prop:spherical-projection-explicit','Foundations/SphereGap',conditional,[],['domain-sobolev','polar-measure'],[
 'Define the angular average as an L2 operator via Fubini; avoid evaluating an arbitrary a.e. representative on a fixed ray.',
 'Prove idempotence, L2 orthogonality, derivative formulas and energy orthogonality separately.',
 'Check the weak derivative across the fiber axis using a locally Lipschitz representative and the null-axis fact.',
 'Keep R(x) as an integration bound; no differentiation of this bound occurs in the projection derivative identities.',
 'Use ambient smooth density and closedness to pass the contraction, energy splitting and angular gap to all domain H1 functions.'])
add('lem:angular-exclusion-explicit','Barrel/AngularGap',conditional,[],['core-spectral-form','domain-sobolev'],[
 'Use (I-P)u as the actual unrestricted Neumann form test.',
 'Prove projection commutes with the weak eigenfunction identity before using its range.',
 'State a strict eigenvalue threshold and derive a positive eventual margin for every sufficiently large p.',
 'Apply to every first eigenfunction, including multiplicity; do not assume simplicity while proving radiality.'])
add('prop:radial-pullback-explicit','Barrel/RadialSpectrum',conditional,[],['domain-sobolev','polar-measure','local-lipschitz-calculus'],[
 'Assume the base is nonempty and the radius has a positive lower bound; justify both probability normalizations.',
 'Approximate a radial H1 function by projecting ambient smooth approximants.',
 'Derive the profile derivatives by the a.e. chain rule for the Lipschitz radius and bound differences in weighted L2.',
 'Identify limiting weak derivatives on compact subsets away from s=0 and prove the exact energy identity by strong convergence.',
 'Construct the profile using the polar L2 isometry, not point evaluation of an a.e. function at a chosen angle.'])
add('lem:radial-density-estimates','Barrel/RadialSpectrum',conditional,[],['domain-sobolev','polar-measure'],[
 'Apply the scalar radial Poincare inequality only to smooth-in-s approximants and pass both sides in L2.',
 'Prove the averaged x-derivative identity with radial compact cutoffs tending to one; no derivative of those cutoffs occurs.',
 'Use positive density bounds to obtain an ordinary base H1 function.',
 'Require Lip(R)<1 and substitute R_max^2<=2Tp only after the exact energy-square inequality.'])
spec['scope']='Specifications for further local proof steps; no Lean declarations are created.'
p.write_text(json.dumps(spec,indent=2)+'\n')
