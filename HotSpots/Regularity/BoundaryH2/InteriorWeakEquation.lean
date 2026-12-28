import HotSpots.Regularity.BoundaryH2.InteriorDifferenceTest
import HotSpots.Regularity.BoundaryH2.BoundaryWeakEquation

/-! The weak equation is tested only by H1 functions compactly supported
inside the full box. No boundary test is required. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.InteriorPDE
variable {n : ℕ} {R : ℝ}
open Rectangles BoundaryPDE

def Admissible (R : ℝ) (φ : Space (n + 1) → ℝ) : Prop :=
  ∃ K : Set (Space (n + 1)), IsCompact K ∧ K ⊆ fullBox (n + 1) R ∧
    ∀ᵐ x ∂volume.restrict (interiorBox n R), x ∉ K → φ x = 0

def WeakEquation (R : ℝ) (A : Space (n + 1) → Space (n + 1) →L[ℝ] Space (n + 1))
    (Du : Space (n + 1) → Space (n + 1)) (f : Space (n + 1) → ℝ)
    (G : Space (n + 1) → Space (n + 1)) : Prop :=
  ∀ (φ : Space (n + 1) → ℝ) (Dφ : Space (n + 1) → Space (n + 1)),
    HasH1Gradient (interiorBox n R) φ Dφ → Admissible R φ →
    (∫ x in interiorBox n R, inner ℝ (A x (Du x)) (Dφ x)) =
      (∫ x in interiorBox n R, f x * φ x) + ∫ x in interiorBox n R, inner ℝ (G x) (Dφ x)

theorem wholeSpace_equation (hR : 0 < R)
    {A : Space (n + 1) → Space (n + 1) →L[ℝ] Space (n + 1)}
    {Du G : Space (n + 1) → Space (n + 1)} {f : Space (n + 1) → ℝ}
    (heq : WeakEquation R A Du f G)
    {φ : Space (n + 1) → ℝ} {Dφ : Space (n + 1) → Space (n + 1)}
    (hφ : HasH1Gradient (wholeSpace n) φ Dφ)
    (hs : ∃ K : Set (Space (n + 1)), IsCompact K ∧ K ⊆ fullBox (n + 1) R ∧
      ∀ᵐ x ∂volume.restrict (wholeSpace n), x ∉ K → φ x = 0) :
    (∫ x in wholeSpace n, inner ℝ ((interiorBox n R).indicator (fun y => A y (Du y)) x) (Dφ x)) =
      (∫ x in wholeSpace n, (interiorBox n R).indicator f x * φ x) +
      ∫ x in wholeSpace n, inner ℝ ((interiorBox n R).indicator G x) (Dφ x) := by
  have hDH : interiorBox n R ⊆ wholeSpace n := by rw [interiorBox_eq_wholeSpace_inter hR]; exact inter_subset_left
  rw [integral_indicator_inner (interiorBox_open _ _).measurableSet hDH,
    integral_indicator_mul (interiorBox_open _ _).measurableSet hDH,
    integral_indicator_inner (interiorBox_open _ _).measurableSet hDH]
  apply heq φ Dφ (hφ.restrict hDH)
  obtain ⟨K, hc, hK, hz⟩ := hs
  exact ⟨K, hc, hK, ae_restrict_of_ae_restrict_of_subset hDH hz⟩

theorem difference_test_admissible {s h : ℝ} (hs : 0 < s) (hsmall : s + |h| < R)
    (η : SmoothCutoff.Coefficient (n + 1)) (hη : tsupport η ⊆ fullBox (n + 1) s)
    (a : Fin (n + 1))
    {u : Space (n + 1) → ℝ} {Du : Space (n + 1) → Space (n + 1)}
    (hu : HasH1Gradient (interiorBox n R) u Du) :
    HasH1Gradient (interiorBox n R) (InteriorDifference.test s η a h u)
      (InteriorDifference.testDerivative s η a h u Du) ∧
      Admissible R (InteriorDifference.test s η a h u) := by
  have hR : 0 < R := by linarith [abs_nonneg h]
  have hDH : interiorBox n R ⊆ wholeSpace n := by rw [interiorBox_eq_wholeSpace_inter hR]; exact inter_subset_left
  refine ⟨(InteriorDifference.test_weak hs hsmall η hη a hu).restrict hDH, ?_⟩
  obtain ⟨K, hc, hK, hz⟩ := InteriorDifference.test_support hs hsmall η hη a u
  exact ⟨K, hc, hK, ae_restrict_of_ae_restrict_of_subset hDH hz⟩

end HotSpots.InteriorPDE
