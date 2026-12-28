import HotSpots.Sobolev.WeakGradient.WeightedMeasure

/-! Representative identities for finite L2 sums. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Filter

namespace HotSpots
variable {α ι : Type*} [MeasurableSpace α] {μ : Measure α}

theorem l2_sum_ae (s : Finset ι) (f : ι → Lp ℝ 2 μ) :
    (∑ i ∈ s, f i : Lp ℝ 2 μ) =ᵐ[μ] fun x => ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using! (Lp.coeFn_zero (E := ℝ) (p := 2) (μ := μ))
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    filter_upwards [Lp.coeFn_add (f i) (∑ j ∈ s, f j), ih] with x ha hs
    rw [ha, Pi.add_apply, hs]

end HotSpots
