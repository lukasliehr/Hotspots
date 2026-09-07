import Mathlib

/-!
# Convex domains and the asymptotic hot spots ratio

The exact definitions from the original `Showcase.lean`, separated so that
support modules do not import the unfinished final theorem. The final target
remains in `Showcase.lean`.

The Neumann Laplacian is defined by its usual weak formulation on H¹(K).
This allows corners, as in the paper, without imposing a smooth boundary
or a pointwise normal derivative. All integrals use Lebesgue measure.
-/

noncomputable section

set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Topology ContDiff

namespace HotSpots

/-- Real Euclidean d-space, with its Euclidean inner product and Lebesgue measure. -/
abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- A domain is nonempty and open. Convexity also implies connectedness.
No boundary smoothness or strict convexity is required. -/
def IsBoundedConvexDomain {d : ℕ} (K : Set (Space d)) : Prop :=
  K.Nonempty ∧ IsOpen K ∧ Bornology.IsBounded K ∧ Convex ℝ K

/-- `G` is the weak gradient of `f ∈ H¹(K)`:
both are square integrable, and
`∫_K f ∂_v φ = -∫_K ⟨G,v⟩ φ` for every `φ ∈ C_c^∞(K)` and direction `v`.
Functions are represented on the ambient space; their values outside K
do not enter this definition. -/
def HasH1Gradient {d : ℕ} (K : Set (Space d))
    (f : Space d → ℝ) (G : Space d → Space d) : Prop :=
  MemLp f 2 (volume.restrict K) ∧
  MemLp G 2 (volume.restrict K) ∧
  ∀ φ : Space d → ℝ,
    ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ K →
    ∀ v : Space d,
      (∫ x in K, f x * (fderiv ℝ φ x) v) =
        -(∫ x in K, inner ℝ (G x) v * φ x)

/-- A nonzero real weak Neumann eigenfunction at eigenvalue μ₁:
`∫_K ⟨∇u,∇v⟩ = μ₁ ∫_K u v` for every `v ∈ H¹(K)`.
The test functions here have no boundary restriction, which encodes the
homogeneous Neumann condition. The positive L² norm excludes the zero vector. -/
def IsNeumannEigenfunction {d : ℕ} (K : Set (Space d))
    (μ₁ : ℝ) (u : Space d → ℝ) : Prop :=
  (0 < ∫ x in K, (u x) ^ 2) ∧
  ∃ Du : Space d → Space d,
    HasH1Gradient K u Du ∧
    ∀ (v : Space d → ℝ) (Dv : Space d → Space d),
      HasH1Gradient K v Dv →
      (∫ x in K, inner ℝ (Du x) (Dv x)) =
        μ₁ * (∫ x in K, u x * v x)

/-- μ₁ is the first nonzero Neumann eigenvalue, and u is a corresponding
eigenfunction: μ₁ is positive and no positive Neumann eigenvalue is smaller. -/
def IsFirstNeumannEigenfunction {d : ℕ} (K : Set (Space d))
    (μ₁ : ℝ) (u : Space d → ℝ) : Prop :=
  0 < μ₁ ∧ IsNeumannEigenfunction K μ₁ u ∧
  ∀ (μ : ℝ) (v : Space d → ℝ),
    0 < μ → IsNeumannEigenfunction K μ v → μ₁ ≤ μ

/-- The first nonzero eigenvalue is simple: every eigenfunction at μ₁ is a
scalar multiple of u in L²(K). Almost-everywhere equality is essential here,
since representatives can differ on null sets or outside K. -/
def IsSimpleFirstNeumannEigenfunction {d : ℕ} (K : Set (Space d))
    (μ₁ : ℝ) (u : Space d → ℝ) : Prop :=
  IsFirstNeumannEigenfunction K μ₁ u ∧
  ∀ v : Space d → ℝ, IsNeumannEigenfunction K μ₁ v →
    ∃ c : ℝ, ∀ᵐ x ∂(volume.restrict K), v x = c * u x

/-- The maximum of u on S, written as the supremum of its image.
For continuous u and nonempty compact S these agree. The theorem uses
S = closure K and S = frontier K for bounded domains in positive dimension. -/
def maxOn {d : ℕ} (S : Set (Space d)) (u : Space d → ℝ) : ℝ :=
  sSup (u '' S)

/-- Equation (1.1): `HS(K,u) = max_{closure K} u / max_{∂K} u`.
These are signed maxima, not maxima of |u|. -/
def HS {d : ℕ} (K : Set (Space d)) (u : Space d → ℝ) : ℝ :=
  maxOn (closure K) u / maxOn (frontier K) u

/-- All ratios in dimension d. The continuous representative on the closure
makes the maxima meaningful. The eigenvalue is allowed to have multiplicity:
the supremum in the paper is over all first nonconstant eigenfunctions. -/
def convexHotSpotsRatios (d : ℕ) : Set ℝ :=
  {r | ∃ (K : Set (Space d)) (μ₁ : ℝ) (u : Space d → ℝ),
    IsBoundedConvexDomain K ∧
    IsFirstNeumannEigenfunction K μ₁ u ∧
    ContinuousOn u (closure K) ∧
    r = HS K u}

/-- Equation (1.1): `C_d^{cvx} = sup_{K,u} HS(K,u)`. -/
def C_cvx (d : ℕ) : ℝ :=
  sSup (convexHotSpotsRatios d)

end HotSpots
