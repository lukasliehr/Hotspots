# Checked Gaussian variance proof variant

The implemented conclusion is stronger than `lem:gaussian-poincare-smooth`:
`StandardGaussian.poincare_contDiff_lipschitz` applies to C1 globally Lipschitz
functions. The written statement assumes C2 and bounded first and second
derivatives. `poincare_smooth` supplies its conclusion, deriving Lipschitz
continuity from the bounded first derivative. No statement or original
problem definition was weakened.

Let X,Y be independent standard Gaussians, and put
U = cos(t) X + sin(t) Y and V = -sin(t) X + cos(t) Y.
The actual covariance K(t) = E[f(X)f(U)] has derivative
E[f(X) Df(U)[V]], justified by uniform polynomial domination. Rotate the
joint law before applying integration by parts. Since
X = cos(t) U - sin(t) V, the derivative becomes

    E[ f(cos(t) U - sin(t) V) <V, grad f(U)> ].

For each fixed U, Gaussian integration by parts in V, in the fixed direction
grad f(U), gives

    K'(t) = -sin(t) E[ <grad f(X), grad f(U)> ].

The function differentiated in this step is only f composed with an affine
map. The gradient at U is constant in V. Therefore no Hessian occurs.
Every Fubini and differentiation step has its absolute-integrability proof.
The correlation is continuous by dominated convergence and is bounded by the
Gaussian gradient energy using 2<a,b> <= |a|^2 + |b|^2 and the equal marginal
laws. The fundamental theorem on [0,pi/2], the exact endpoint expectations,
and the integral of sin give the variance inequality with constant one.

For arbitrary Lipschitz f, the implementation uses actual normalized compact
bump kernels whose outer radii are 2^(-n) and whose inner/outer ratio is fixed.
The proved convolution gradient formula identifies the gradients of the
smooth approximants with convolutions of the locally integrable gradient of
f. Mathlib's `ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable`
then supplies almost-everywhere gradient convergence by Lebesgue
differentiation. The proved Gaussian density gives absolute continuity, so
the exceptional set is also Gaussian null. The gradients are bounded by the
original Lipschitz constant. Dominated convergence proves the energy limit;
linear-growth domination proves the first- and second-moment limits. Passing
the C1 inequality to the limit proves `poincare_lipschitz`.

This removes the need to estimate second derivatives of the approximants.
It does not infer gradient convergence merely from uniform convergence of
function values. The actual almost-everywhere gradient convergence is proved
and audited in `GaussianMollifierApproximation.lean`.
