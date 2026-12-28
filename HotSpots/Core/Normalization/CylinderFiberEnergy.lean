import HotSpots.Core.Normalization.CylinderFiberSupremum
import HotSpots.Core.Normalization.IntervalWeightedSobolev
import HotSpots.Core.Normalization.ProductProbabilityWeight
import HotSpots.Sobolev.Cylinder.CylinderSlices

/-! Fiber maxima are controlled by the actual product Sobolev energy. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
open MeasureTheory Set Filter
namespace HotSpots.Cylinder
open WeightedSobolev
variable {n : ℕ} {A c : ℝ} {B : Set (Space n)}

theorem integral_fiberSup_sq_le (hA : 0 < A) (ho : IsOpen B) (hb : Bornology.IsBounded B)
    (hconv : Convex ℝ B) (hn : B.Nonempty)
    (WI : Weight (Interval.domain A)) (WB : Weight B) [SFinite WI.measure] [SFinite WB.measure]
    (hc : 0 < c) (hd : ∀ᵐ z ∂volume.restrict (Interval.domain A), c ≤ (WI.density z : ℝ))
    {f : Space (n + 1) → ℝ} {G : Space (n + 1) → Space (n + 1)}
    (hf : ContinuousOn f (closure (domain A B))) (hw : HasH1Gradient (domain A B) f G)
    (hi : Integrable (fun y => fiberSup A f y ^ 2) WB.measure) :
    (∫ y, fiberSup A f y ^ 2 ∂WB.measure) ≤ ((2 / A + 2 * A) / c) *
      ((∫ z, f z ^ 2 ∂(ProductCylinderWeight.productWeight WI WB).measure) +
        (∫ z, ‖G z‖ ^ 2 ∂(ProductCylinderWeight.productWeight WI WB).measure)) := by
  let W := ProductCylinderWeight.productWeight WI WB
  have hF : MemLp f 2 W.measure := W.memLp_iff.mpr hw.1
  have hG : MemLp G 2 W.measure := W.memLp_iff.mpr hw.2.1
  have hAx : MemLp (fun z => axial n (G z)) 2 W.measure := (axial n).comp_memLp' hG
  have hFI := (ProductCylinderWeight.point_weighted WI WB).integrable_comp_of_integrable hF.integrable_sq
  have hAI := (ProductCylinderWeight.point_weighted WI WB).integrable_comp_of_integrable hAx.integrable_sq
  simp only [Function.comp_def] at hFI hAI
  have hK : 0 ≤ (2 / A + 2 * A) / c := by positivity
  have hsections := WB.ae_iff.mpr (weak_pair_sections hA ho hb hconv hn hw)
  have hpoint : ∀ᵐ y ∂WB.measure, fiberSup A f y ^ 2 ≤ ((2 / A + 2 * A) / c) *
      ((∫ x, f (ProductCylinderWeight.point n (x, y)) ^ 2 ∂WI.measure) +
       (∫ x, axial n (G (ProductCylinderWeight.point n (x, y))) ^ 2 ∂WI.measure)) := by
    filter_upwards [hsections, WB.ae_iff.mpr (ae_restrict_mem ho.measurableSet)] with y hy hyB
    obtain ⟨x, hx, he⟩ := fiberSup_attained hA hf (subset_closure hyB)
    rw [← he, sq_abs]
    exact RealLine.continuous_weak_pair_weighted_square hA WI hc hd
      (fiber_continuous hA hf (subset_closure hyB)) hy hx
  have hle := integral_mono_ae hi ((hFI.integral_prod_right.add hAI.integral_prod_right).const_mul _) hpoint
  rw [integral_const_mul] at hle
  simp only [Pi.add_apply, Function.comp_apply] at hle
  rw [integral_add hFI.integral_prod_right hAI.integral_prod_right,
    ← ProductCylinderWeight.integral_base WI WB hF.integrable_sq,
    ← ProductCylinderWeight.integral_base WI WB hAx.integrable_sq] at hle
  apply hle.trans
  apply mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) hK
  apply integral_mono hAx.integrable_sq hG.norm.integrable_sq
  intro z
  have h := axial_norm_le n (G z)
  simpa only [Real.norm_eq_abs, sq_abs] using (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr h

end HotSpots.Cylinder
