import json
from pathlib import Path
bp=Path('blueprint');p=bp/'proofs/expansion-specs.json';j=json.loads(p.read_text())
package='Existing bounded-continuous L2 density for finite regular restricted volume, regularity under finite restriction, Haar change of variables for nonsingular linear maps and translations, smooth compact convolution differentiation, Fubini/Jensen, finite-dimensional compactness and elementary grids. Domain smooth density and compact inclusion are constructed in the supplement from these primitives; no domain extension or Rellich theorem is assumed.'
j['prerequisite_packages']['convex-domain-analysis']=package
j['prerequisite_packages']['domain-sobolev']='For bounded nonempty open convex domains the exact graph, uniqueness/closedness, ambient smooth H1 density, compact inclusion, bounded C1 chain rule and level-set/truncation formulas now have explicit proofs. Cylinder longitudinal endpoint traces and mixed compact realization are also constructed. Curved boundary traces, general mixed smooth density, needed boundary estimates and general reflection interfaces remain unproved. Use the proved convex specializations where they match; do not assume the full original input:sobolev has been discharged.'
j['prerequisite_packages']['core-spectral-form']='The actual cylinder mixed form, compact realization and a nonnegative ground state now have explicit constructions; the numerical core eigenvalue comparison uses only these. Strict positivity, simplicity, regularity, reflection splitting and normalization estimates in other core arguments remain separate unproved obligations.'
records=[
('lem:convex-inner-buffer','Foundations/DomainSobolev',['basic-analysis'],[
'Use a positive interior ball and 0<t<1; prove a uniform buffer about the closure, not only that interior points stay inside.',
'Justify the closure point case with a strictly positive radius margin and a nearby interior point.',
'Keep the factor 1/(2t) in the explicit buffer and prove the expanded set is bounded and open.']),
('lem:affine-l2-continuity','Foundations/DomainSobolev',['basic-analysis','convex-domain-analysis'],[
'Prove the pullback descends to a.e. classes by nonsingular affine change of variables.',
'Use determinant factor t^d and inclusion H_t(D) in D to bound its L2 operator norm.',
'Approximate using ambient bounded continuous functions for restricted finite volume, then use uniform continuity on the compact closure.',
'Do not assume Sobolev extension or approximation while proving this L2 statement.']),
('lem:weak-affine-pullback','Foundations/DomainSobolev',['basic-analysis','convex-domain-analysis'],[
'Transport compact smooth tests to D and compute the t^{-1} test derivative and Jacobian explicitly.',
'Use the gradient t times G composed with H_t; omitting t gives the wrong weak identity.',
'Prove convergence of both components on D from the preceding L2 pullback result.']),
('lem:local-l2-mollification','Foundations/DomainSobolev',['basic-analysis','convex-domain-analysis'],[
'Obtain uniform small-translation continuity on a bounded set by approximating on one fixed compact ball containing all small translates.',
'Use Jensen and Fubini for the exact convolution approximation estimate.',
'Zero-extend both components only to define convolution; do not claim this extension has a global weak gradient.',
'Keep kernel support strictly within the proved neighborhood buffer when transferring the weak derivative onto the kernel.',
'Prove the mollification is ambient smooth with compact support.']),
('thm:convex-smooth-density','Foundations/DomainSobolev',['basic-analysis','convex-domain-analysis'],[
'First shrink, then choose a mollifier scale separately for each shrunken pair, using its explicit positive buffer.',
'Produce a single sequence whose values and gradients both converge in L2; pass to weighted norms using the upper bound.',
'The approximants are ambient smooth restrictions. Their supports are not required to lie inside D, since that would impose Dirichlet data.']),
('lem:convex-cell-poincare','Foundations/DomainSobolev',['basic-analysis','convex-domain-analysis'],[
'Prove positive finite cell volume and the exact double-integral variance formula.',
'Split the segment parameter at 1/2 and change the x variable on one half and the y variable on the other to avoid a divergent Jacobian.',
'Keep the explicit nonsharp factor 2^(d-1) times squared diameter.',
'Pass the inequality from ambient smooth functions by the newly proved convex density theorem.']),
('thm:convex-compact-inclusion','Foundations/DomainSobolev',['basic-analysis','hilbert-spectral','convex-domain-analysis'],[
'Use an orthonormal-coordinate grid and prove only finitely many cells meet the bounded domain.',
'Prove the discarded faces are null and each nonempty open cell intersection is convex with positive volume.',
'Construct the averaging map as a bounded finite-rank L2 operator and prove the explicit mesh error.',
'Use finite nets and L2 completeness to prove compactness; transfer it to equivalent weighted norms.',
'The dimension-dependent estimate is for fixed-domain compactness, not the sharp or dimension-uniform spectral gap.']),
('cor:convex-neumann-realization','Foundations/NeumannSpectrum',['basic-analysis','hilbert-spectral','convex-domain-analysis'],[
'Instantiate the prior resolvent and compact spectral results with the actual compact inclusion just proved.',
'Use connectedness for the simple zero eigenspace and identify the next eigenvalue as the least positive one.',
'For weight one invoke the exact Showcase bridge; retain its unrestricted Neumann test class.',
'Do not infer continuity on the closure or simplicity of the first positive eigenvalue.']),
('lem:bounded-c1-chain','Foundations/DomainSobolev',['basic-analysis','convex-domain-analysis'],[
'Use a globally bounded scalar derivative and finite volume to obtain value and gradient L2 membership.',
'Compose ambient smooth approximants, split the two gradient errors and use dominated convergence on the term multiplied by the limiting gradient.',
'Apply actual graph closedness; do not simply apply the classical chain rule to a weak representative.']),
('lem:level-set-truncations','Foundations/DomainSobolev',['basic-analysis','convex-domain-analysis'],[
'Prove the gradient vanishes on each fixed level set by a shrinking scalar cutoff and gradient uniqueness at the zero function.',
'Construct the absolute-value gradient by smooth square-root regularization; use the level-set result for indicator gradient formulas.',
'Prove graph continuity of positive and negative parts using an a.e. subsequence and the zero-level gradient identity.',
'Keep statements a.e. and transfer norms to positive bounded weights.']),
('lem:cylinder-slices-explicit','Foundations/DomainSobolev',['basic-analysis','convex-domain-analysis'],[
'Choose a smooth approximation with summable squared errors and use Tonelli to obtain convergence for a.e. fiber.',
'Apply closedness of the exact interval graph to the limiting section pair, then its AC representative theorem.',
'Do not intersect exceptional sets over an uncountable family of tests or evaluate an arbitrary a.e. class on one chosen fiber.']),
('prop:cylinder-endpoint-trace','Foundations/DomainSobolev',['basic-analysis','convex-domain-analysis'],[
'Prove endpoint measurability through a.e. limits of smooth traces and boundedness through the integrated interval estimate.',
'Use the unique AC section representatives and establish independence of approximation.',
'Prove agreement with continuous closure representatives only when that continuity is supplied.',
'Prove truncation commutation and the exact AC endpoint integration-by-parts formula.',
'This constructs only the two longitudinal cylinder faces, not a generic curved-boundary trace.']),
('cor:cylinder-mixed-realization','Foundations/NeumannSpectrum',['basic-analysis','hilbert-spectral','convex-domain-analysis'],[
'Define the mixed space as the kernel of the actual endpoint trace and prove compactness of its inclusion.',
'Check compact interior tests belong and no nonzero constant belongs.',
'Obtain the positive lowest eigenvalue from the constructed spectrum and preserve all mixed tests on that face only.',
'Prove stability under the exact truncations used later without assuming the constant test belongs to the mixed domain.']),
('lem:form-ground-nonnegative','Foundations/NeumannSpectrum',['basic-analysis','hilbert-spectral','convex-domain-analysis'],[
'Apply absolute value to a minimizer for the lowest eigenvalue in the whole chosen form space.',
'Use the level-set gradient identity to prove exact equality of energies, and trace commutation for mixed membership.',
'Prove the weak eigenidentity of the minimizer by quadratic variation.',
'Do not apply this to the first positive Neumann eigenvector: absolute value generally destroys its mean-zero condition.',
'Conclude only nonnegativity and nonzero norm, not strict positivity or simplicity.']),
('prop:resolvent-order-explicit','Foundations/NeumannHeat',['basic-analysis','hilbert-spectral','convex-domain-analysis'],[
'Construct the s-dependent resolvent by Riesz with the equivalent L2-plus-s-energy norm.',
'Test against the negative part and against (u-1)_+ with their actual gradient formulas and mixed trace membership.',
'Prove the spectral coefficient formula and both L2 and essential-Linfinity contractions.',
'Use the constant pair only for the full Neumann identity R_s 1=1; mixed spaces give only 0<=R_s 1<=1.']),
('cor:heat-order-explicit','Foundations/NeumannHeat',['basic-analysis','hilbert-spectral','convex-domain-analysis'],[
'Prove convergence of N-fold resolvents to the actual spectral semigroup by its coefficient formula and dominated Parseval.',
'Pass a.e. order bounds using L2-closedness of order intervals.',
'Use the constant eigenfunction and self-adjointness for Neumann mass preservation.',
'Do not infer pointwise boundary regularity, a heat kernel or diffusion identification from these order properties.']),
('cor:convex-density-discharge','Foundations/DomainSobolev',['basic-analysis','convex-domain-analysis','polar-measure'],[
'Check actual barrel convexity, boundedness and positive radius before instantiating ambient smooth density.',
'Discharge the exact density and closedness premises of the angular/radial and product-core gradient arguments.',
'Keep all other local hypotheses and do not claim density for arbitrary nonconvex domains or every mixed boundary condition.'])]
base='E has positive finite Euclidean dimension; D is nonempty, bounded, open and convex. Weak pairs and graph norms are exactly those already constructed from Showcase-style tests; unless weighted explicitly, measure is restricted Lebesgue volume.'
for label,file,packages,conditions in records:
 context=base
 if label in ['lem:affine-l2-continuity','lem:weak-affine-pullback']:context+=' Choose an interior ball B(a,r) in D and 0<t<1, and put H_t(x)=a+t(x-a), O_t=H_t^{-1}(D).'
 if label=='lem:local-l2-mollification':context='E is a positive finite-dimensional Euclidean space; K is bounded measurable and F is a globally L2 function with finite-dimensional Hilbert codomain. For the weak-gradient assertion use a bounded open neighborhood O of the compact closure of D, an explicit buffer b>0, and a kernel scale 0<delta<b. Zero extension is for convolution only.'
 if label in ['lem:cylinder-slices-explicit','prop:cylinder-endpoint-trace','cor:cylinder-mixed-realization']:context='A>0, B is a bounded nonempty open convex set in Euclidean R^n, and D=(0,A) times B with Euclidean product norm and Lebesgue product measure. The trace is on the x=0 or x=A face and uses AC fiber representatives. Equivalent weights satisfy measurable 0<m<=w<=M<infinity.'
 if label in ['lem:form-ground-nonnegative','prop:resolvent-order-explicit','cor:heat-order-explicit']:context=base+' Use measurable weights 0<m<=w<=M<infinity. V is the full graph or the proved cylinder trace-zero subspace, with the actual compact eigenbasis. Order and infinity bounds are a.e./essential, not pointwise boundary assertions.'
 j['steps'].append({'id':label,'proposed_file':'HotSpots/'+file+'.lean','readiness':'candidate_for_existing_api_composition; not_typechecked','additional_proof_dependencies':[],'prerequisite_packages':packages,'acceptance_conditions':conditions,'formalization_context':context,'status':'written_argument_not_kernel_verified'})
for step in j['steps']:
 if step['id']=='lem:core-mixed-explicit':
  step['readiness']='candidate_for_existing_api_composition; not_typechecked'
  step['prerequisite_packages']=['basic-analysis','interval-spectral-form','convex-domain-analysis','hilbert-spectral']
  step['acceptance_conditions']=['Construct the actual cylinder mixed form and choose a nonnegative ground state by lem:form-ground-nonnegative; do not assume strict positivity or simplicity.','Use a.e. AC slices and the proved endpoint trace for the longitudinal integration by parts. No mixed smooth density is required.','Check the scalar interval eigenfunction is an actual cylinder test by a C1 endpoint extension.','Show the integral against the positive interval eigenfunction is positive using nonnegative nonzero L2 norm.','Define pi_n as the Gaussian density normalized on the transverse ball and retain the exact factor 1-p_n in the denominator.','Use the already constructed interval spectral convergence for epsilon=D_*/n.']
  step['formalization_context']='A=4, B=B_n is a bounded nonempty open ball, 2<=a_n(y)<=b is measurable with b finite, epsilon>=0, and V_n=|y|^2+a_n(y)x+epsilon*x^2. The mixed boundary condition is zero trace at x=0. pi_n is proportional to exp(-|y|^2) on B; p_n=pi_n{a_n!=2}<1. lambda_n is the actual lowest mixed form eigenvalue, not an assumed regular eigenfunction parameter.'
 if step['id'] in ['prop:conditional-weak','prop:spherical-projection-explicit','prop:radial-pullback-explicit']:
  step['additional_proof_dependencies'].append('thm:convex-smooth-density')
  step['acceptance_conditions']=[s.replace('the actual ambient smooth density premise still needs a proof.','the convex-domain density theorem now discharges the smooth-density premise for the actual convex domains.') for s in step['acceptance_conditions']]
p.write_text(json.dumps(j,indent=2)+'\n')
