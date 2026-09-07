import json
from pathlib import Path
p=Path('blueprint')
specs=[]
def add(label,module,mode,deps,foundations,acceptance):
 specs.append(dict(id=label,proposed_file='HotSpots/'+module+'.lean',readiness=mode,additional_proof_dependencies=deps,prerequisite_packages=foundations,acceptance_conditions=acceptance,status='written_argument_not_kernel_verified'))
local='candidate_for_existing_api_composition; not_typechecked'
conditional='conditional_local_argument; named_foundations_still_required'
add('lem:interval-zero','Core/IntervalSpectrum',local,[],['basic-analysis'],[
 'Use arbitrary locally integrable real functions and tests with compact support strictly inside the open interval.',
 'Construct the primitive of the zero-integral test and prove its entire closed support stays in the interval.',
 'Conclude a.e. equality using the open-set fundamental lemma, without silently requiring global integrability.'])
add('lem:interval-ac','Core/IntervalSpectrum',local,[],['basic-analysis'],[
 'Begin with the actual distributional weak derivative pair in L2, not an assumed classical derivative.',
 'Construct the AC representative on the closed interval and prove both endpoint evaluation bounds.',
 'Prove the converse integration-by-parts identity and uniqueness including the endpoints.'])
add('lem:interval-regularity','Core/IntervalSpectrum',local,[],['basic-analysis','ordinary-ode'],[
 'Treat Neumann and mixed test spaces separately; mixed tests have the zero trace at the left endpoint.',
 'Apply the representative theorem first to f and then to the weighted flux, obtaining C2 via its integral equation.',
 'Use affine admissible tests to derive boundary conditions and prove both weak/classical directions.'])
add('lem:weight-minmax','Core/IntervalSpectrum',conditional,[],['interval-spectral-form'],[
 'State common form domains and positive lower/upper weight bounds before invoking min-max.',
 'Keep the Neumann zero eigenvalue in the spectral ordering or use variance as the infimum over constants.',
 'Do not transfer a fixed weighted mean-zero condition unchanged to a different measure.'])
add('prop:interval-uniform','Core/IntervalSpectrum',conditional,[],['interval-spectral-form','basic-analysis','ordinary-ode'],[
 'Keep one uniform positive gap for every epsilon in the chosen closed parameter interval.',
 'Construct the positive A-normalized ground representative and prove full C1 convergence, not only subsequential convergence.',
 'Justify the spectral form-energy identity and use sup(lambda*exp(-2*lambda)) = 1/(2*e) for one-unit smoothing.',
 'Prove the uniform-in-a Neumann lower bound and all displayed infinity operator estimates.'])
add('lem:conditional-kernel','Core/SpectralGap',local,[],['basic-analysis'],[
 'Specify and bound the positive normalizing integral and all differentiation dominators.',
 'Record the negative covariance sign and negative rank-one term in the marginal Hessian.',
 'For C1,1 inputs state the Hessian identity a.e., and use fixed constants before the dimension limit.'])
add('prop:conditional-weak','Core/SpectralGap',conditional,[],['domain-sobolev'],[
 'Use an actual H1-dense smooth sequence from an available domain result.',
 'Show conditional means and covariance expressions converge in their respective L2 spaces.',
 'Use closedness to identify the limiting weak gradient; do not just apply a smooth chain rule to H1 functions.'])
add('prop:core-variance-explicit','Core/SpectralGap',conditional,['lem:conditional-kernel'],['marginal-gap','domain-sobolev','interval-spectral-form'],[
 'Show h_n > 0 on a sufficiently large tail before division.',
 'Prove the conditional slice bound first on smooth functions and pass it by density.',
 'Use the displayed C_x,n and C_y,n and derive one common nonnegative error tending to zero.'])
add('lem:core-mixed-explicit','Core/SpectralGap',conditional,[],['core-spectral-form','domain-sobolev'],[
 'Check admissibility at the killed face and every reflecting face, including the transverse conormal.',
 'Use the positive integral of the two eigenfunctions before dividing for the lower bound.',
 'Keep the same unnormalized transverse factor in numerator and denominator for the upper bound.'])
add('lem:coupling-explicit','Analysis/ConvexNeumann',conditional,[],['reflected-sde'],[
 'Use the same Brownian path so the difference has locally bounded variation.',
 'Check both normal signs and regulator support; prove the squared-distance inequality as a measure inequality.',
 'Regularize the distance by sqrt(distance_squared + alpha_squared) so zeros cause no division error.'])
add('prop:actual-hot-explicit','Core/Normalization',conditional,[],['reflected-sde','stochastic-calculus'],[
 'Build both strong solutions on a space with independent Brownian coordinates and independent stationary OU initial data.',
 'Continue the actual transverse motion after killing with OU drift using the same transverse noise.',
 'Choose t0 from fixed statistic margins, then n0, and prove constants are uniform over actual initial points.'])
add('lem:projection-explicit','Core/ProductMixing',conditional,['prop:interval-uniform','lem:core-mixed-explicit'],['transverse-heat-mixing'],[
 'Prove the exact three-term operator identity with exp(Delta_n*t), not a separate exp(lambda_0*t) loss.',
 'Bound the rank-one projection norm uniformly by a positive denominator.',
 'Choose fixed K>1 and exhibit all three errors as sequences tending to zero.'])
add('lem:normalization-explicit','Core/Normalization',conditional,['prop:actual-hot-explicit','lem:projection-explicit','prop:hot'],['reflected-sde','stochastic-calculus','diffusion-semigroup-identification','core-spectral-form'],[
 'Compare killed observables on a common probability space up to plateau exit or killing.',
 'Prove the stopped supermartingale inequality with zero killing value and zero reflecting derivative.',
 'Retain reaction amplification in every bad-event error and prove it vanishes.',
 'The Gaussian integral is unnormalized: retain c_n times Gamma(B_n), then explicitly bound the omitted mass.',
 'Obtain both inequalities for c_n and uniformity in the Gaussian variance parameter.'])
add('lem:brownian-exit','Core/TransverseHeat',conditional,[],['stochastic-calculus','diffusion-semigroup-identification'],[
 'Use a submartingale maximum over the entire time interval and its Gaussian quadratic exponential moment.',
 'Pass from finite grids to continuous time including the non-strict threshold.',
 'Compare coupled observables via the first-hit event, not an endpoint-only tail.'])
add('lem:lipschitz-mollifier','Foundations/WeakTransport',local,[],['basic-analysis','local-lipschitz-calculus'],[
 'Use a global real Lipschitz extension and existing integration by parts as the preferred route.',
 'Prove agreement of weak and a.e. classical gradients and their Euclidean norm bound.',
 'Keep the convolution support inside the open domain and record its unit integral and approximation bound.',
 'Check derivative signs when transferring differentiation from the kernel onto the weak derivative.'])
add('lem:transport-commutator','Foundations/WeakTransport',local,[],['local-lipschitz-calculus'],[
 'Prove the residual bound by subtracting the convolution of a dot grad(F), which is zero a.e.',
 'Use translation invariance for each fixed convolution center.',
 'Apply the chain rule to smooth F_delta along a compact interior curve, then let delta tend to zero.',
 'Never restrict an a.e. identity directly to a single characteristic curve.'])
add('prop:characteristics-explicit','Foundations/WeakTransport',local,[],['ordinary-ode','local-lipschitz-calculus'],[
 'Include the radial-sign hypothesis; this specializes the original transport input to the actual wing geometry.',
 'Construct a globally bounded Lipschitz extension using projection onto the ball and prove radial invariance.',
 'Truncate the backward curve away from z=0 before mollifying, then pass to the continuous entrance trace.',
 'Prove existence as well as uniqueness; check the a.e. PDE of the formula by differentiability along local characteristics.',
 'Extend equality to the whole closed cylinder by continuity.'])
add('lem:wing-flow-explicit','Wings/Transport',local,['lem:clipping','lem:hcalc'],['ordinary-ode','wing-compactness'],[
 'Fix n before sending m to infinity and ensure r_m >= 1/2 on the entire ball.',
 'Give a common Lipschitz bound and a vanishing uniform difference for the vector fields.',
 'Verify the explicit clipping ODE in all three coordinate regions, including the junctions.',
 'Keep characteristic times in [0,1] and use uniqueness of all subsequential limits for full convergence.'])
packages={
 'basic-analysis': 'Lebesgue integration, AC primitive/FTC, fundamental lemma for compact smooth tests, compactness and finite-dimensional calculus. Individual APIs require checking; no domain PDE theory is included.',
 'ordinary-ode': 'Picard existence, uniqueness, continuation for a bounded globally Lipschitz field, and Gronwall. Pinned Mathlib has ODE infrastructure, but the exact composite finite-time flow interface has not been typechecked here.',
 'local-lipschitz-calculus': 'The pinned source contains Rademacher, Lipschitz integration by parts, real Lipschitz extension and smooth convolution differentiation. Local adaptation and the commutator are new problem-specific proof tasks.',
 'interval-spectral-form': 'Construct the weighted interval mixed/Neumann closed form, compact spectral realization, min-max, orthonormal basis, semigroup and exact form-domain/energy identities. Not supplied by a source name for a generic spectral theorem.',
 'domain-sobolev': 'Actual domain H1 space, smooth density, trace, weak-gradient closedness and bridges to the exact Showcase predicate. Not established by these local conditional calculations.',
 'core-spectral-form': 'Actual weighted core mixed ground state, positivity, variational and weak identities, regularity and normalization. This is an existing blueprint dependency, not a new axiom.',
 'marginal-gap': 'Poincare inequality on a ball for the actual C1,1 strongly convex marginal potential, with constant reciprocal to its a.e. Hessian bound.',
 'reflected-sde': 'Actual strong reflected/killed SDE solution maps, normal regulators, pathwise uniqueness, Brownian common-space constructions, strong Markov property and invariant OU law.',
 'stochastic-calculus': 'Continuous-time Brownian motion, stochastic integrals, Ito, martingale inequalities and the specific hot-path estimates with their required uniformity.',
 'transverse-heat-mixing': 'Actual transverse Markov semigroup, invariant probability, contraction and the dimension-dependent mixing estimate of lem:ou-mixing.',
 'diffusion-semigroup-identification': 'Identify the actual diffusion transition operator with the exact weighted/unweighted Neumann or killed form semigroup and justify the eigenfunction expectation identity.',
 'wing-compactness': 'Uniform compactness, Lipschitz bounds and core/oddness identification for actual wing eigenfunctions, as established conditionally in the earlier supplement.'}
(p/'proofs/expansion-specs.json').write_text(json.dumps({'scope':'Specifications for 18 further proof steps; no Lean declarations are created.', 'prerequisite_packages':packages,'steps':specs},indent=2)+'\n')
