import HotSpots.Heat.Ultracontractivity.ClosureEssentialNorm

/-! Almost-everywhere order extends to continuous representatives on
the closure of an open Euclidean domain. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set
namespace HotSpots.DomainBasics

theorem closure_le_of_ae {d : ℕ} {K : Set (Space d)} {f g : Space d → ℝ}
    (ho : IsOpen K) (hf : ContinuousOn f (closure K)) (hg : ContinuousOn g (closure K))
    (h : ∀ᵐ x ∂volume.restrict K, f x ≤ g x) :
    ∀ x ∈ closure K, f x ≤ g x := by
  have he : EqOn f (fun x => min (f x) (g x)) (closure K) := by
    apply continuous_representatives_agree ho hf (hf.inf' hg)
    filter_upwards [h] with x hx
    exact (min_eq_left hx).symm
  intro x hx
  rw [he hx]
  exact min_le_right _ _

theorem closure_nonneg_of_ae {d : ℕ} {K : Set (Space d)} {u : Space d → ℝ}
    (ho : IsOpen K) (hu : ContinuousOn u (closure K))
    (h : ∀ᵐ x ∂volume.restrict K, 0 ≤ u x) :
    ∀ x ∈ closure K, 0 ≤ u x :=
  closure_le_of_ae ho continuousOn_const hu h

end HotSpots.DomainBasics
