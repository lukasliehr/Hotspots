from pathlib import Path
import json
p=Path('blueprint/proofs/expansion-specs.json');j=json.loads(p.read_text())
j['prerequisite_packages']['hilbert-spectral']='Existing L2 completeness, Hilbert 2-norm products and closed subspaces, Riesz/adjoint, compact self-adjoint eigenspace theorem, Hilbert basis/Parseval, and elementary compactness. The resolvent, spectral ordering, min-max and form-domain consequences are proved explicitly in the supplement; no domain compact embedding is included in this package.'
j['prerequisite_packages']['interval-spectral-form']='Now constructed mathematically in prop:interval-spectral-realization and instantiated in cor:interval-spectral-discharge, from the exact weak-gradient graph, Riesz/compact spectral APIs and interval AC/Arzela-Ascoli. Formal implementation is still unverified. This does not identify a stochastic semigroup.'
j['prerequisite_packages']['domain-sobolev']='The exact weak-gradient Hilbert graph, uniqueness, closedness and form-to-Showcase bridge now have proofs in prop:weak-gradient-hilbert and prop:weak-eigen-bridge. Actual ambient smooth H1 density, higher-dimensional trace and compactness remain unproved interfaces. Use the new graph closedness proof where applicable; do not assume density follows from it.'
records=[
('lem:weak-test-functionals','Foundations/DomainSobolev',['basic-analysis','hilbert-spectral'],[
'Use restricted Lebesgue L2 classes and the Euclidean 2-norm sum; prove both test factors are L2 even on an unbounded open set.',
'Prove integral well-definedness, linearity and the displayed continuity bound before constructing the kernel.',
'Reduce only constant directions to a finite orthonormal basis; retain every compact smooth scalar test.']),
('lem:weak-gradient-unique','Foundations/DomainSobolev',['basic-analysis'],[
'Apply the open-set fundamental lemma to each zero-extended gradient-coordinate difference; discharge local integrability and support conditions.',
'Use a finite union of null sets to conclude vector equality.',
'Preserve a.e. invariance of both components, including arbitrary ambient values outside the domain.']),
('prop:weak-gradient-hilbert','Foundations/DomainSobolev',['basic-analysis','hilbert-spectral'],[
'Build the exact weak-pair subspace as the intersection of the continuous test-functional kernels, using existing Lp quotients.',
'Use WithLp 2 (Prod L2Scalar L2Vector), not the default sup-norm product.',
'Prove both projection bounds and first-coordinate injectivity from gradient uniqueness.',
'Conclude full weak-gradient closedness; do not assert smooth H1 density from closedness.']),
('lem:weak-gradient-weighted','Foundations/DomainSobolev',['basic-analysis','hilbert-spectral'],[
'Assume measurable strictly positive lower and finite upper bounds; prove equality of null sets and equivalence of the two L2 norms.',
'Keep the distributional derivative identity unweighted; only scalar product and energy use the weight.',
'Prove completeness and the form/inclusion bounds, and handle positive probability normalization.']),
('lem:smooth-weak-gradient','Foundations/DomainSobolev',['basic-analysis'],[
'Integrate the compactly supported C1 product in each coordinate using FTC/Fubini, then recover all directions.',
'Check classical gradient integrability explicitly; noncompact ambient smoothness alone does not imply L2 membership.',
'Admit the constant test only when restricted volume is finite.']),
('lem:zero-gradient-constant','Foundations/DomainSobolev',['basic-analysis','local-lipschitz-calculus'],[
'Mollify only where kernel supports remain inside the open domain and differentiate using the actual compact-test weak identity.',
'Obtain a.e. local constants from test-integral convergence, with the explicit compact-neighborhood error bound; do not assume domain H1 mollifier density.',
'Use positive-volume intersections for consistency of constants, connectedness for one common value, and a countable subcover for the global a.e. conclusion.',
'Use positive weights to pass zero energy to zero gradient.']),
('lem:weak-eigen-identities','Foundations/NeumannSpectrum',['basic-analysis'],[
'Test the actual eigenfunction against itself, the constant pair and other eigenfunctions; justify every integral.',
'Keep the all-H1 Neumann test class. Mixed problems cannot use the constant test.',
'Derive closure sign extrema only with boundedness/continuity; do not infer a positive frontier maximum.']),
('prop:weak-eigen-bridge','Assembly/ShowcaseBridge',['basic-analysis','hilbert-spectral'],[
'Use the literal existing Showcase definitions, including MemLp, all ambient compact tests/directions and all unrestricted H1 pairs in the eigenidentity.',
'Prove representative/class maps both ways and nontriviality using injectivity.',
'Firstness includes positivity and the eigenpair assertion; simplicity includes firstness plus one-dimensionality.',
'Preserve a.e. scalar equality rather than pointwise equality on the ambient space.']),
('prop:neumann-resolvent','Foundations/NeumannSpectrum',['basic-analysis','hilbert-spectral'],[
'Construct h_f by Riesz on the actual complete closed form subspace and set T = J composed with its Hilbert adjoint.',
'Prove symmetry, positivity, operator bound and injectivity; for injectivity use compact tests and the fundamental lemma, not an unproved H1 density theorem.',
'Keep compactness conditional on the actual inclusion J; a closed graph alone is not compact.',
'Prove both directions of tau = 1/(1+lambda), including the form-domain lift.',
'For mixed uses prove separately that the trace-defined subspace is closed and contains compact tests.']),
('thm:compact-form-spectrum','Foundations/NeumannSpectrum',['basic-analysis','hilbert-spectral'],[
'Use the infinite-dimensional ContinuousLinearMap compact spectral theorem; do not accidentally use the finite-dimensional theorem earlier in the same file.',
'Derive finiteness above every positive eigenvalue threshold and an ordered countable eigenbasis with multiplicities.',
'Prove the lifted Hilbert basis and exact form-domain coefficient characterization, including the converse.',
'Prove both min-max inequalities using the first eigenvectors and dimension counting.',
'Use the connected-domain zero-gradient result for the Neumann constant kernel. Actual J compactness remains an explicit hypothesis.']),
('lem:spectral-heat-explicit','Foundations/NeumannHeat',['basic-analysis','hilbert-spectral'],[
'Construct the L2-convergent series and prove semigroup, contraction, self-adjointness and strong continuity from coefficient estimates.',
'Use the form-domain coefficient characterization to obtain the weak-gradient energy bound with constant 1/(2 e t).',
'Do not claim order preservation, heat-kernel regularity or diffusion identification from the diagonal spectral series alone.']),
('lem:interval-compactness-explicit','Core/IntervalSpectrum',['basic-analysis','hilbert-spectral'],[
'Use the unique continuous AC representatives of the exact one-dimensional weak pairs.',
'Apply Arzela-Ascoli with explicit uniform bound and one-half Holder modulus, then pass uniform convergence to weighted L2.',
'Prove the mixed trace subspace is the kernel of bounded endpoint evaluation and contains all compact tests.',
'No multidimensional Rellich or trace theorem is an input to this interval result.']),
('prop:interval-spectral-realization','Core/IntervalSpectrum',['basic-analysis','ordinary-ode','hilbert-spectral'],[
'Instantiate the constructed resolvent and compact spectrum on the actual full/mixed interval spaces.',
'Use weak-to-classical ODE regularity to establish eigenspace simplicity.',
'Prove the absolute-value ground minimizer is an actual mixed weak eigenfunction by quadratic variation, then use ODE uniqueness for strict positivity.',
'Normalize at the positive endpoint and prove derivative positivity by the flux integral.',
'Do not depend on prop:interval-uniform while constructing its spectral prerequisite.']),
('cor:interval-spectral-discharge','Core/IntervalSpectrum',['basic-analysis','ordinary-ode','hilbert-spectral'],[
'Instantiate every spectral hypothesis of the earlier uniform interval proposition with the newly constructed form and semigroup.',
'Handle normalization by scaling both form and scalar product.',
'Conclude the actual interval analytic estimates; leave killed/reflected diffusion identification explicitly separate.'])]
for label,file,packages,conditions in records:
 j['steps'].append({'id':label,'proposed_file':'HotSpots/'+file+'.lean','readiness':'candidate_for_existing_api_composition; not_typechecked','additional_proof_dependencies':[], 'prerequisite_packages':packages,'acceptance_conditions':conditions,'status':'written_argument_not_kernel_verified'})
for s in j['steps']:
 if s['id'] in ['lem:weight-minmax','prop:interval-uniform']:
  s['readiness']='candidate_for_existing_api_composition; not_typechecked'
  s['additional_proof_dependencies'].append('prop:interval-spectral-realization')
  s['acceptance_conditions'].append('The earlier interval spectral interface now has a construction in prop:interval-spectral-realization; instantiate it instead of adding an existence axiom.')
 if s['id'] in ['prop:conditional-weak','prop:spherical-projection-explicit','prop:radial-pullback-explicit']:
  s['additional_proof_dependencies'].append('prop:weak-gradient-hilbert')
  s['acceptance_conditions'].append('Weak-gradient closedness is now available from prop:weak-gradient-hilbert; the actual ambient smooth density premise still needs a proof.')
p.write_text(json.dumps(j,indent=2)+'\n')
