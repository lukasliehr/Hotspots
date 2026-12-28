import Mathlib

/-!
# Convex domains and the asymptotic hot spots ratio

The statement numbers and the notation follow `Results/results.pdf`. Each definition appears
before its first use. The proofs are in `Showcase_WithProofs.lean`.

## Statements

* Lemma 1.1 is `ratio_well_defined`.
* Theorem 1.2 is `ratio_lower_bound`.
* Theorem 1.3 is `ratio_upper_bound`.
* Corollary 1.4 is `constant_limit`.

## Reading the statements

* `Space d` is ℝᵈ with the Euclidean norm. For a set K in ℝᵈ, `closure K` is K̄ and
  `frontier K` is ∂K.
* `∫ x in K, f x` is the integral of f over K with respect to Lebesgue measure, which Lean
  calls `volume`. `MemLp f 2 (volume.restrict K)` means f ∈ L²(K), and
  `∀ᵐ x ∂(volume.restrict K), P x` means that P(x) holds for almost every x ∈ K.
* `fderiv ℝ φ x v` is the derivative of φ at x in the direction v, and `inner ℝ a b` is a · b.
  `ContDiff ℝ ∞ φ` means that φ is smooth, and `tsupport φ` is the closed support of φ.
* `sSup A` is the supremum of a set A of real numbers, and `u '' S` is the image of S under u.
  Lean assigns the value 0 to the supremum of a set that is empty or not bounded above, and
  to a quotient with denominator 0. Neither case occurs below. By Lemma 1.1 the two maxima in
  the hot spots ratio are attained and its denominator is positive. By Theorems 1.2 and 1.3
  the set of hot spots ratios is nonempty and bounded above in every sufficiently large
  dimension.
* `Real.sqrt (Real.exp 1)` is √e, and `Tendsto C atTop (𝓝 a)` means C(d) → a as d → ∞.
* `∧` means “and”, `→` means “implies”, and `∃ d₀, ∀ d ≥ d₀, …` means “for every
  sufficiently large d”.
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

/-! ## Results -/

/-- Lemma 1.1. Let d ≥ 1, let K ⊆ ℝᵈ be a bounded convex domain, and let u be an
eigenfunction for the first nonzero Neumann eigenvalue of K that is continuous on K̄.
Then u attains its maximum over K̄ and its maximum over ∂K, the maximum over ∂K is
positive, and HS(K,u) ≥ 1. -/
theorem ratio_well_defined {d : ℕ} (hd : 1 ≤ d) {K : Set (Space d)} {μ₁ : ℝ}
    {u : Space d → ℝ} (hK : IsBoundedConvexDomain K)
    (hu : IsFirstNeumannEigenfunction K μ₁ u) (hcont : ContinuousOn u (closure K)) :
    (∃ x ∈ closure K, u x = maxOn (closure K) u) ∧
    (∃ x ∈ frontier K, u x = maxOn (frontier K) u) ∧
    0 < maxOn (frontier K) u ∧ 1 ≤ HS K u := by
  sorry

/-- Theorem 1.2. For every η > 0 and every sufficiently large d there are a bounded convex
domain K ⊆ ℝᵈ, whose first nonzero Neumann eigenvalue μ₁ is simple, and an eigenfunction u
for μ₁ that is continuous on K̄ and satisfies HS(K,u) > √e − η. -/
theorem ratio_lower_bound (η : ℝ) (hη : 0 < η) :
    ∃ d₀ : ℕ, ∀ d ≥ d₀, ∃ (K : Set (Space d)) (μ₁ : ℝ) (u : Space d → ℝ),
      IsBoundedConvexDomain K ∧
      IsSimpleFirstNeumannEigenfunction K μ₁ u ∧
      ContinuousOn u (closure K) ∧
      HS K u > Real.sqrt (Real.exp 1) - η := by
  sorry

/-- Theorem 1.3. For every η > 0 and every sufficiently large d, every hot spots ratio in
dimension d is less than √e + η. -/
theorem ratio_upper_bound (η : ℝ) (hη : 0 < η) :
    ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ (K : Set (Space d)) (μ₁ : ℝ) (u : Space d → ℝ),
      IsBoundedConvexDomain K →
      IsFirstNeumannEigenfunction K μ₁ u →
      ContinuousOn u (closure K) →
      HS K u < Real.sqrt (Real.exp 1) + η := by
  sorry

/-- Corollary 1.4. The hot spots constants of convex domains tend to √e as d → ∞. -/
theorem constant_limit :
    Tendsto C_cvx atTop (𝓝 (Real.sqrt (Real.exp 1))) := by
  sorry

end HotSpots
