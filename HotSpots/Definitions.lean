import Mathlib

/-!
# Definitions

The definitions of `Showcase.lean`, in the form used by the proofs. From `namespace HotSpots`
to the definition of `C_cvx` this file agrees with `Showcase.lean` word for word.

The Neumann eigenvalue problem is posed in its weak form on H¹(K). This requires no regularity
of the boundary, so convex domains with corners are included. All integrals are taken with
respect to Lebesgue measure.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Filter Set
open scoped Topology ContDiff

namespace HotSpots

/-! ## Domains and Neumann eigenfunctions -/

/-- The Euclidean space ℝᵈ with its inner product and Lebesgue measure. -/
abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- A bounded convex domain is a nonempty bounded open convex subset of ℝᵈ. Nothing is
assumed about the regularity of its boundary. -/
def IsBoundedConvexDomain {d : ℕ} (K : Set (Space d)) : Prop :=
  K.Nonempty ∧ IsOpen K ∧ Bornology.IsBounded K ∧ Convex ℝ K

/-- G is the weak gradient of f ∈ H¹(K). Both f and G are square integrable on K, and
∫_K f ∂ᵥφ = −∫_K (G · v) φ for every φ ∈ C_c^∞(K) and every direction v. The functions
f and G are defined on ℝᵈ, but only their values on K enter. -/
def HasH1Gradient {d : ℕ} (K : Set (Space d))
    (f : Space d → ℝ) (G : Space d → Space d) : Prop :=
  MemLp f 2 (volume.restrict K) ∧
  MemLp G 2 (volume.restrict K) ∧
  ∀ φ : Space d → ℝ,
    ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ K →
    ∀ v : Space d,
      (∫ x in K, f x * (fderiv ℝ φ x) v) =
        -(∫ x in K, inner ℝ (G x) v * φ x)

/-- u is a Neumann eigenfunction of K with eigenvalue μ₁. That is, u ∈ H¹(K) does not vanish
almost everywhere in K, and ∫_K ∇u · ∇v = μ₁ ∫_K u v for every v ∈ H¹(K). The functions v
are not restricted near ∂K, which is the weak form of the Neumann condition ∂u/∂ν = 0. -/
def IsNeumannEigenfunction {d : ℕ} (K : Set (Space d))
    (μ₁ : ℝ) (u : Space d → ℝ) : Prop :=
  (0 < ∫ x in K, (u x) ^ 2) ∧
  ∃ Du : Space d → Space d,
    HasH1Gradient K u Du ∧
    ∀ (v : Space d → ℝ) (Dv : Space d → Space d),
      HasH1Gradient K v Dv →
      (∫ x in K, inner ℝ (Du x) (Dv x)) =
        μ₁ * (∫ x in K, u x * v x)

/-- μ₁ is the first nonzero Neumann eigenvalue of K, and u is an eigenfunction for μ₁.
That is, μ₁ > 0 and every positive Neumann eigenvalue of K is at least μ₁. -/
def IsFirstNeumannEigenfunction {d : ℕ} (K : Set (Space d))
    (μ₁ : ℝ) (u : Space d → ℝ) : Prop :=
  0 < μ₁ ∧ IsNeumannEigenfunction K μ₁ u ∧
  ∀ (μ : ℝ) (v : Space d → ℝ),
    0 < μ → IsNeumannEigenfunction K μ v → μ₁ ≤ μ

/-- In addition, the eigenvalue μ₁ is simple. Every eigenfunction for μ₁ agrees almost
everywhere in K with a multiple of u. -/
def IsSimpleFirstNeumannEigenfunction {d : ℕ} (K : Set (Space d))
    (μ₁ : ℝ) (u : Space d → ℝ) : Prop :=
  IsFirstNeumannEigenfunction K μ₁ u ∧
  ∀ v : Space d → ℝ, IsNeumannEigenfunction K μ₁ v →
    ∃ c : ℝ, ∀ᵐ x ∂(volume.restrict K), v x = c * u x

/-! ## The hot spots ratio -/

/-- The supremum of u over S. It is the maximum of u over S if S is nonempty and compact
and u is continuous on S. -/
def maxOn {d : ℕ} (S : Set (Space d)) (u : Space d → ℝ) : ℝ :=
  sSup (u '' S)

/-- The hot spots ratio HS(K,u) = max_{K̄} u / max_{∂K} u. Both maxima are those of u
itself and not of |u|. -/
def HS {d : ℕ} (K : Set (Space d)) (u : Space d → ℝ) : ℝ :=
  maxOn (closure K) u / maxOn (frontier K) u

/-- The set of all hot spots ratios in dimension d. Here K ranges over the bounded convex
domains in ℝᵈ, and u ranges over the eigenfunctions for the first nonzero Neumann eigenvalue
of K that are continuous on K̄. The eigenvalue need not be simple. -/
def convexHotSpotsRatios (d : ℕ) : Set ℝ :=
  {r | ∃ (K : Set (Space d)) (μ₁ : ℝ) (u : Space d → ℝ),
    IsBoundedConvexDomain K ∧
    IsFirstNeumannEigenfunction K μ₁ u ∧
    ContinuousOn u (closure K) ∧
    r = HS K u}

/-- The hot spots constant of convex domains in dimension d, which is the supremum of all
hot spots ratios in dimension d. -/
def C_cvx (d : ℕ) : ℝ :=
  sSup (convexHotSpotsRatios d)

end HotSpots
