import HotSpots.Sobolev.WeakGradient.WeakGradient

/-! Finite sums of actual scalar/vector weak pairs. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.HasH1Gradient
variable {d : ℕ} {D : Set (Space d)}

theorem sum {I : Type*} (s : Finset I) (f : I → Space d → ℝ) (G : I → Space d → Space d)
    (h : ∀ i ∈ s, HasH1Gradient D (f i) (G i)) : HasH1Gradient D (∑ i ∈ s, f i) (∑ i ∈ s, G i) := by
  classical
  revert h
  induction s using Finset.induction_on with
  | empty => intro _; simpa only [Finset.sum_empty] using! (HasH1Gradient.zero D)
  | @insert i s hi ih =>
    intro h
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

end HotSpots.HasH1Gradient
