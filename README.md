# Convex domains and the asymptotic hot spots ratio

Lean formalization of the asymptotic value of the hot spots ratio of convex domains. The supremum of the hot spots ratio over the bounded convex domains in $\mathbb{R}^d$ tends to $\sqrt e$ as $d\to\infty$.

[**Read the results**](Results/results.pdf) · [LaTeX source](Results/results.tex) · [**Lean statements**](Showcase.lean) · [**Lean proofs**](Showcase_WithProofs.lean)

Let $K\subseteq\mathbb{R}^d$ be a bounded convex domain and let $u$ be an eigenfunction for its first nonzero Neumann eigenvalue. The hot spots conjecture of Rauch asserts that $u$ attains its maximum over $\overline K$ on the boundary. The hot spots ratio

$$
\mathrm{HS}(K,u)=\frac{\max_{\overline K}u}{\max_{\partial K}u}
$$

is at least one, and it is equal to one exactly when this is the case. The conjecture fails for convex domains in high dimensions by a theorem of [de Dios Pont](https://arxiv.org/abs/2412.06344), and the supremum of the hot spots ratio over the connected Lipschitz domains in $\mathbb{R}^d$ tends to $\sqrt e$ by a theorem of [de Dios Pont, Hsu and Taylor](https://arxiv.org/abs/2508.16321). The results below show that convex domains have the same asymptotic constant.

## Formalized results

The numbers follow [Results/results.pdf](Results/results.pdf). Each number links to its statement. Each name links to its proof in namespace `HotSpots`.

| Statement | Result | Lean proof |
| --- | --- | --- |
| [Lemma 1.1](Showcase.lean#L129) | Let $d\ge1$ and let $u$ be an eigenfunction for the first nonzero Neumann eigenvalue of a bounded convex domain $K\subseteq\mathbb{R}^d$ that is continuous on $\overline K$. Then $\max_{\partial K}u>0$ and $\mathrm{HS}(K,u)\ge1$. | [`ratio_well_defined`](Showcase_WithProofs.lean#L28) |
| [Theorem 1.2](Showcase.lean#L140) | For every $\eta>0$ and every sufficiently large $d$ there is a bounded convex domain $K\subseteq\mathbb{R}^d$ with simple first nonzero Neumann eigenvalue and an eigenfunction $u$ such that $\mathrm{HS}(K,u)>\sqrt e-\eta$. | [`ratio_lower_bound`](Showcase_WithProofs.lean#L41) |
| [Theorem 1.3](Showcase.lean#L150) | For every $\eta>0$ and every sufficiently large $d$, every hot spots ratio in dimension $d$ is less than $\sqrt e+\eta$. | [`ratio_upper_bound`](Showcase_WithProofs.lean#L51) |
| [Corollary 1.4](Showcase.lean#L159) | The supremum $C_d^{\mathrm{cvx}}$ of the hot spots ratios in dimension $d$ tends to $\sqrt e$ as $d\to\infty$. | [`constant_limit`](Showcase_WithProofs.lean#L66) |

The eigenvalue problem is posed in its weak form on $H^1(K)$, which requires no regularity of $\partial K$. The supremum in Corollary 1.4 is taken over all eigenfunctions for the first nonzero Neumann eigenvalue that are continuous on $\overline K$, whether or not this eigenvalue is simple. Theorem 1.3 is also a consequence of the theorem of de Dios Pont, Hsu and Taylor. The proof given here treats convex domains and uses only Mathlib.

## Reading the Lean files

Start with [Showcase.lean](Showcase.lean). It imports only Mathlib, contains every definition that the four statements use and explains the notation. [Showcase_WithProofs.lean](Showcase_WithProofs.lean) proves the same four statements. Its definitions are those of [Definitions.lean](HotSpots/Definitions.lean), which agree word for word with the definitions of the showcase.

Lean assigns the value $0$ to the supremum of a set of real numbers that is empty or not bounded above, and to a quotient with denominator $0$. Neither case occurs in the statements. By Lemma 1.1 the two maxima in the hot spots ratio are attained and its denominator is positive. By Theorems 1.2 and 1.3 the set of hot spots ratios is nonempty and bounded above in every sufficiently large dimension.

## The proof

**The upper bound.** Let $d\ge2$ and let $u$ be an eigenfunction for the first nonzero Neumann eigenvalue $\mu$ of $K$ with $\max_{\partial K}u=1$. Since $\mu$ is smaller than the first Dirichlet eigenvalue of $K$, the problem $-\Delta w=\mu w$ in $K$ with $w=1$ on $\partial K$ has a solution $w$, and $u\le w$. This solution is $w=1+\mu\int_0^\infty e^{\mu t}H_t1\thinspace dt$, where $H_t$ is the Dirichlet heat semigroup of $K$, and $H_t1$ is at most the integral of the Gaussian heat kernel over $K$. Let $R$ be the radius of the ball with the volume of $K$. Then $\mu R^2\le d+2$, and for every $c>1$ the time $T=cR^2/(2d)$ gives the bound

$$
\mathrm{HS}(K,u)\le\frac{E}{1-\delta E},\qquad E=e^{c(d+2)/(2d)},\qquad\delta=e^{-d(\log c-1+1/c)/2}.
$$

It holds if $\delta E<1$, which is the case for all large $d$, and its right side tends to $e^{c/2}$ as $d\to\infty$.

**The lower bound.** Let $D\subseteq\mathbb{R}^k$ be a bounded convex domain with a convex Lipschitz potential $V\ge0$. Suppose that the first nonzero eigenvalue $\lambda$ of the Neumann problem on $D$ with weight $e^{-V}$ is simple, and let $\varphi$ be an eigenfunction with $\max\varphi=\max|\varphi|=1$. If $2\lambda T<1$, then the barrels

$$
K_p=\bigl\lbrace(x,w)\in D\times\mathbb{R}^p:\ |w|<\sqrt{2Tp}\thinspace\bigl(1-V(x)/p\bigr)\bigr\rbrace
$$

are bounded convex domains in $\mathbb{R}^{k+p}$ whose first nonzero Neumann eigenvalue is simple for large $p$, and the hot spots ratios of their suitably signed eigenfunctions converge as $p\to\infty$ to

$$
\frac{\max_{[0,T]\times\overline D}e^{\lambda t}P_t\varphi}{\max\bigl\lbrace 1,\ \max_{[0,T]\times\partial D}e^{\lambda t}P_t\varphi\bigr\rbrace},
$$

where $P_t$ is the Neumann heat semigroup of $D$ without weight. It therefore suffices to find weighted domains for which this quotient is close to $\sqrt e$. They are cylinders $(-4-\sqrt2m,4+\sqrt2m)\times B(0,2\sqrt n)$ in $\mathbb{R}^{1+n}$. On the core $|x|<4$ the potential is $a(y)|x|+Cx^2/n+|y|^2$, where $2\le a(y)\le b$ depends on three empirical statistics of the coordinates of $y$. On the two wings $|x|>4$ it is the maximum of a convex extension of the core potential and a confining barrier. For suitable parameters the eigenvalue $\lambda$ is as close as desired to $\lambda_0=1+\kappa^2$, where $\kappa\in(0,\pi/4)$ solves $4\kappa+\arctan\kappa=\pi$. This is the first eigenvalue of $-\psi''+2\psi'=\lambda\psi$ on $(0,4)$ with $\psi(0)=0$ and $\psi'(4)=0$. The quotient then exceeds $e^{\lambda_0(T-\delta)}-\varepsilon$, and $T\to1/(2\lambda_0)$ and $\delta\to0$ give $\sqrt e$.

The folders of [HotSpots](HotSpots) follow these steps. Each module is filed under the step for which it was written, even when other steps use it as well.

| Folder | Contents | Entry points |
| --- | --- | --- |
| [Sobolev](HotSpots/Sobolev) | The space $H^1(K)$ of the definitions as a Hilbert space. Density of smooth functions, compactness of the inclusion into $L^2(K)$ and the Nash inequality on bounded convex domains. Traces and reflections on cylinders. Functions with zero boundary values. | [DomainSobolev](HotSpots/Sobolev/WeakGradient/DomainSobolev.lean), [ConvexSmoothDensity](HotSpots/Sobolev/Approximation/ConvexSmoothDensity.lean), [ConvexCompactInclusion](HotSpots/Sobolev/Compactness/ConvexCompactInclusion.lean), [ConvexNash](HotSpots/Sobolev/Compactness/ConvexNash.lean) |
| [Spectrum](HotSpots/Spectrum) | Resolvents and eigenfunction expansions for the Neumann, mixed and Dirichlet problems. Positivity and simplicity of ground states. In dimension at least two the first nonzero Neumann eigenvalue is smaller than the first Dirichlet eigenvalue. | [CompactFormSpectrum](HotSpots/Spectrum/Forms/CompactFormSpectrum.lean), [ConvexNeumannSpectrum](HotSpots/Spectrum/Forms/ConvexNeumannSpectrum.lean), [LowestSubspaceSimplicity](HotSpots/Spectrum/GroundState/LowestSubspaceSimplicity.lean), [DirichletNeumannComparison](HotSpots/Spectrum/Dirichlet/DirichletNeumannComparison.lean) |
| [Heat](HotSpots/Heat) | The Neumann heat semigroup of a bounded convex domain with a convex potential, and the mixed and Dirichlet heat semigroups. Preservation of order, smoothing from $L^2$ to $L^\infty$, stability under approximation of the domain and the potential, the gradient estimate $\lVert\nabla P_tf\rVert_\infty\le\lVert f\rVert_\infty/\sqrt{2t}$, continuity up to the boundary, and comparison principles. | [FormHeat](HotSpots/Heat/Semigroup/FormHeat.lean), [NeumannHeatOrder](HotSpots/Heat/Semigroup/NeumannHeatOrder.lean), [HeatTwoInfinity](HotSpots/Heat/Ultracontractivity/HeatTwoInfinity.lean), [ActualNeumannGradient](HotSpots/Heat/Gradient/ActualNeumannGradient.lean), [NeumannContinuousHeat](HotSpots/Heat/Continuity/NeumannContinuousHeat.lean) |
| [Regularity](HotSpots/Regularity) | Regularity up to the boundary for the Neumann problem on smooth domains, by difference quotients, extension operators and local charts. Smoothness of the heat flow for positive times. | [AtlasNeumannRegularity](HotSpots/Regularity/Elliptic/AtlasNeumannRegularity.lean), [ActualNeumannFiniteRealization](HotSpots/Regularity/SmoothHeat/ActualNeumannFiniteRealization.lean) |
| [Gaussian](HotSpots/Gaussian) | Gaussian integration by parts and polar coordinates. The Poincaré inequalities for the Gaussian measure and for the sphere. | [GaussianPoincareLipschitz](HotSpots/Gaussian/GaussianPoincareLipschitz.lean), [SpherePoincare](HotSpots/Gaussian/SpherePoincare.lean) |
| [Ratio](HotSpots/Ratio) | Lemma 1.1. A first eigenfunction is positive at some point of the boundary. The cube has an eigenfunction with hot spots ratio one. | [RatioBasics](HotSpots/Ratio/RatioBasics.lean), [FirstFrontierSigns](HotSpots/Ratio/FirstFrontierSigns.lean), [CubeRatioOne](HotSpots/Ratio/CubeRatioOne.lean) |
| [UpperBound](HotSpots/UpperBound) | Theorem 1.3 and the limit in Corollary 1.4. | [VolumeInertiaBound](HotSpots/UpperBound/VolumeInertiaBound.lean), [NeumannDirichletMajorant](HotSpots/UpperBound/NeumannDirichletMajorant.lean), [DirichletGaussianDomination](HotSpots/UpperBound/DirichletGaussianDomination.lean), [GaussianUpperBound](HotSpots/UpperBound/GaussianUpperBound.lean), [GaussianUpperLimit](HotSpots/UpperBound/GaussianUpperLimit.lean) |
| [Core](HotSpots/Core) | The eigenvalue problem on the interval and the constant $\lambda_0$. The empirical statistics, the convexity of the core potential, the spectral gap of the core, and the heat estimates for its first eigenfunction. | [IntervalBaselineRoot](HotSpots/Core/Interval/IntervalBaselineRoot.lean), [CorePotentialConvexity](HotSpots/Core/Potential/CorePotentialConvexity.lean), [CoreSpectralDischarge](HotSpots/Core/SpectralGap/CoreSpectralDischarge.lean), [AnalyticCoreNormalization](HotSpots/Core/Normalization/AnalyticCoreNormalization.lean), [AnalyticTransverseEstimates](HotSpots/Core/TransverseHeat/AnalyticTransverseEstimates.lean) |
| [Wings](HotSpots/Wings) | The geometry of the wings, the confinement of the eigenfunctions to the core, the limit of their first eigenvalues and eigenfunctions, the transport of the eigenfunction along the wings, and the heat estimates on the boundary. | [WingGeometry](HotSpots/Wings/Geometry/WingGeometry.lean), [WingSpectralLimit](HotSpots/Wings/SpectralLimit/WingSpectralLimit.lean), [ActualWingProfileAssembly](HotSpots/Wings/Transport/ActualWingProfileAssembly.lean), [AnalyticWingHeat](HotSpots/Wings/BoundaryHeat/AnalyticWingHeat.lean) |
| [Barrel](HotSpots/Barrel) | The barrels are bounded convex domains. Their low eigenfunctions are radial in $w$, their first eigenvalues and eigenfunctions converge to those of the weighted problem, and their hot spots ratios converge. | [BarrelGeometry](HotSpots/Barrel/Geometry/BarrelGeometry.lean), [BarrelAngularExclusion](HotSpots/Barrel/Angular/BarrelAngularExclusion.lean), [BarrelActualSpectralLimit](HotSpots/Barrel/RadialSpectrum/BarrelActualSpectralLimit.lean), [PolynomialBarrelUniformHeat](HotSpots/Barrel/HeatLift/PolynomialBarrelUniformHeat.lean) |
| [Assembly](HotSpots/Assembly) | The weighted domains with quotient close to $\sqrt e$, the barrels over them, and Theorem 1.2. | [AnalyticFiniteBase](HotSpots/Assembly/AnalyticFiniteBase.lean), [BarrelFiniteWitness](HotSpots/Assembly/BarrelFiniteWitness.lean), [AnalyticMainAssembly](HotSpots/Assembly/AnalyticMainAssembly.lean) |

## Build

The toolchain is [Lean v4.33.0](lean-toolchain). Mathlib is pinned in [lake-manifest.json](lake-manifest.json). The library has 1,656 modules, and its first build takes about 25 minutes on a machine with 20 cores.

```bash
lake exe cache get
lake build
```

The four `sorry` warnings in [Showcase.lean](Showcase.lean) mark the intentionally omitted proofs. [Showcase_WithProofs.lean](Showcase_WithProofs.lean) supplies all four proofs, and its build prints their axioms, which are `propext`, `Quot.sound` and `Classical.choice`. [comparator.json](comparator.json) lists the two showcase modules and the four statements.
