"""Read-only search of Mathlib. Run at a project root with .lake/packages/mathlib.

The regex matches are leads for human inspection, not proofs of API equivalence.
Zero matches document the scope of the absence search, not mathematical impossibility.
"""
from pathlib import Path
import json, re, subprocess

root = Path('.lake/packages/mathlib')
patterns = {
    'neumann': r'neumann',
    'domain_sobolev': r'(?:weak|distributional).{0,30}(?:deriv|gradient)|HasH1|Sobolev',
    'domain_compactness_trace': r'Rellich|Kondrachov|trace theorem|extension operator|Lipschitz domain',
    'heat_pde': r'heat.{0,25}(?:semigroup|equation|kernel)|heatKernel|HeatEquation|HeatSemigroup',
    'operator_semigroups': r'MarkovSemigroup|DiffusionSemigroup|strongly continuous semigroup|C0Semigroup|Hille.Yosida|Dirichlet form',
    'stochastic_calculus': r'\bIt[oôō](?:\b|_)|stochastic integral|stochasticIntegral|quadratic variation|QuadraticVariation|semimartingale',
    'reflected_diffusion': r'Skorokhod|local time|reflected Brownian|Ornstein|Feynman|killed Brownian|normal reflection|\bSDE\b',
    'convex_spectral_gap': r'Bochner.{0,20}(?:identity|formula)|Bakry|Emery|Brascamp|log.Sobolev|Poincar[eé].{0,35}(?:inequality|constant)|spectral gap',
    'spectral_variational': r'Courant.Fischer|min.max principle|Rayleigh|spectral theorem|compact.{0,25}self.adjoint',
    'special_spectral': r'Sturm.Liouville|spherical harmonic|Laplace.Beltrami|Sz[eé]g[oő]|Weinberger|Faber.Krahn|hot spots|HotSpots|de Dios Pont',
    'maximum_principle': r'maximum principle|comparison principle|strong maximum|Harnack',
    'transport_pde': r'transport equation|method of characteristics|vanishing viscosity|viscosity solution',
    'density_mollification': r'mollif|smooth approximation|convex.{0,25}convolution',
    'probability_bounds': r'Hoeffding|Chernoff|Doob|subgaussian|subGaussian|exponential martingale',
    'ode_flow': r'Picard.Lindel[oö]f|Gronwall|continuous.{0,20}dependence|flow of|IsIntegralCurve',
}
compiled = {name: re.compile(pattern, re.I) for name, pattern in patterns.items()}
hits = {name: [] for name in patterns}
files = sorted((root / 'Mathlib').rglob('*.lean'))
for path in files:
    content = path.read_text()
    active = {name: pattern for name, pattern in compiled.items() if pattern.search(content)}
    if not active:
        continue
    for n, line in enumerate(content.splitlines(), 1):
        for name, pattern in active.items():
            if pattern.search(line):
                hits[name].append({'file': str(path.relative_to(root)), 'line': n, 'text': line.strip()})
result = {
    'mathlib_revision': subprocess.check_output(['git', '-C', str(root), 'rev-parse', 'HEAD'], text=True).strip(),
    'mathlib_commit': subprocess.check_output(['git', '-C', str(root), 'show', '-s', '--format=%H%n%ci%n%s', 'HEAD'], text=True).strip(),
    'lean_version': subprocess.check_output(['/home/lukas/.elan/bin/lean', '--version'], text=True).strip(),
    'files_searched': len(files),
    'searches': {name: {'regex': patterns[name], 'count': len(hits[name]), 'matches': hits[name]} for name in patterns},
}
print(json.dumps(result, indent=2, ensure_ascii=False))
