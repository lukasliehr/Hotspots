import HotSpots.Regularity.BoundaryH2.BoundaryDifferenceTest
import HotSpots.Regularity.BoundaryH2.InvariantDomainDifference

/-! The original full H1 test equation is retained at the physical boundary.
Extension of its integrands to the half space permits exact tangential
discrete integration by parts. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.BoundaryPDE
variable {n : ℕ} {R : ℝ}
open Rectangles

def Admissible (R : ℝ) (φ : Space (n + 1) → ℝ) : Prop :=
  ∃ K : Set (Space (n + 1)), IsCompact K ∧ K ⊆ fullBox (n + 1) R ∧
    ∀ᵐ x ∂volume.restrict (halfBox n R), x ∉ K → φ x = 0

def WeakEquation (R : ℝ) (A : Space (n + 1) → Space (n + 1) →L[ℝ] Space (n + 1))
    (Du : Space (n + 1) → Space (n + 1)) (f : Space (n + 1) → ℝ)
    (G : Space (n + 1) → Space (n + 1)) : Prop :=
  ∀ (φ : Space (n + 1) → ℝ) (Dφ : Space (n + 1) → Space (n + 1)),
    HasH1Gradient (halfBox n R) φ Dφ → Admissible R φ →
    (∫ x in halfBox n R, inner ℝ (A x (Du x)) (Dφ x)) =
      (∫ x in halfBox n R, f x * φ x) + ∫ x in halfBox n R, inner ℝ (G x) (Dφ x)

theorem integral_indicator_inner {d : ℕ} {D H : Set (Space d)} (hD : MeasurableSet D)
    (hDH : D ⊆ H) {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f g : Space d → E) :
    (∫ x in H, inner ℝ (D.indicator f x) (g x)) = ∫ x in D, inner ℝ (f x) (g x) := by
  calc
    _ = ∫ x in H, D.indicator (fun y => inner ℝ (f y) (g y)) x := by
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by by_cases hx : x ∈ D <;> simp [hx]
    _ = _ := by rw [integral_indicator hD, Measure.restrict_restrict_of_subset hDH]

theorem integral_indicator_mul {d : ℕ} {D H : Set (Space d)} (hD : MeasurableSet D)
    (hDH : D ⊆ H) (f g : Space d → ℝ) :
    (∫ x in H, D.indicator f x * g x) = ∫ x in D, f x * g x := by
  calc
    _ = ∫ x in H, D.indicator (fun y => f y * g y) x := by
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by by_cases hx : x ∈ D <;> simp [hx]
    _ = _ := by rw [integral_indicator hD, Measure.restrict_restrict_of_subset hDH]

theorem halfSpace_equation (hR : 0 < R)
    {A : Space (n + 1) → Space (n + 1) →L[ℝ] Space (n + 1)}
    {Du G : Space (n + 1) → Space (n + 1)} {f : Space (n + 1) → ℝ}
    (heq : WeakEquation R A Du f G)
    {φ : Space (n + 1) → ℝ} {Dφ : Space (n + 1) → Space (n + 1)}
    (hφ : HasH1Gradient (halfSpace n) φ Dφ)
    (hs : ∃ K : Set (Space (n + 1)), IsCompact K ∧ K ⊆ fullBox (n + 1) R ∧
      ∀ᵐ x ∂volume.restrict (halfSpace n), x ∉ K → φ x = 0) :
    (∫ x in halfSpace n, inner ℝ ((halfBox n R).indicator (fun y => A y (Du y)) x) (Dφ x)) =
      (∫ x in halfSpace n, (halfBox n R).indicator f x * φ x) +
      ∫ x in halfSpace n, inner ℝ ((halfBox n R).indicator G x) (Dφ x) := by
  have hDH : halfBox n R ⊆ halfSpace n := by rw [halfBox_eq_halfSpace_inter hR]; exact inter_subset_left
  rw [integral_indicator_inner (halfBox_open _ _).measurableSet hDH,
    integral_indicator_mul (halfBox_open _ _).measurableSet hDH,
    integral_indicator_inner (halfBox_open _ _).measurableSet hDH]
  apply heq φ Dφ (hφ.restrict hDH)
  obtain ⟨K, hc, hK, hz⟩ := hs
  exact ⟨K, hc, hK, ae_restrict_of_ae_restrict_of_subset hDH hz⟩

theorem difference_test_admissible {s h : ℝ} (hs : 0 < s) (hsmall : s + |h| < R)
    (η : SmoothCutoff.Coefficient (n + 1)) (hη : tsupport η ⊆ fullBox (n + 1) s)
    (a : Fin (n + 1)) (ha : a ≠ Fin.last n)
    {u : Space (n + 1) → ℝ} {Du : Space (n + 1) → Space (n + 1)}
    (hu : HasH1Gradient (halfBox n R) u Du) :
    HasH1Gradient (halfBox n R) (BoundaryDifference.test s η a h u)
      (BoundaryDifference.testDerivative s η a h u Du) ∧
      Admissible R (BoundaryDifference.test s η a h u) := by
  have hR : 0 < R := by linarith [abs_nonneg h]
  have hDH : halfBox n R ⊆ halfSpace n := by rw [halfBox_eq_halfSpace_inter hR]; exact inter_subset_left
  refine ⟨(BoundaryDifference.test_weak hs hsmall η hη a ha hu).restrict hDH, ?_⟩
  obtain ⟨K, hc, hK, hz⟩ := BoundaryDifference.test_support hs hsmall η hη a ha u
  exact ⟨K, hc, hK, ae_restrict_of_ae_restrict_of_subset hDH hz⟩

end HotSpots.BoundaryPDE
