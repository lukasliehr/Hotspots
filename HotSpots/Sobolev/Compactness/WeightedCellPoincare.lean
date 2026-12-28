import HotSpots.Sobolev.Compactness.WeightRestriction
import HotSpots.Sobolev.Compactness.ConvexCellPoincare
import HotSpots.Sobolev.Compactness.FiniteAveragingNash

/-! The actual weighted mean minimizes error, giving the sharp density ratio in cell Poincare. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Metric

namespace HotSpots.ConvexDomain

variable {d : ℕ} {U : Set (Space d)}

theorem weighted_cell_poincare (W : BoundedWeight (volume.restrict U))
    (ho : IsOpen U) (hb : Bornology.IsBounded U) (hc : Convex ℝ U) (hn : U.Nonempty)
    {f : Space d → ℝ} {G : Space d → Space d} (hf : HasH1Gradient U f G)
    {L : ℝ} (hdiam : ∀ x ∈ U, ∀ y ∈ U, dist x y ≤ L) :
    (∫ x, (f x - FiniteMean.mean W.measure f) ^ 2 ∂W.measure) ≤
      ((W.upper : ℝ) / W.lower) * ((2 : ℝ) ^ d / 2) * L ^ 2 * ∫ x, ‖G x‖ ^ 2 ∂W.measure := by
  let : IsFiniteMeasure (volume.restrict U) := ⟨by simpa using hb.measure_lt_top (μ := volume)⟩
  let c := FiniteMean.mean (volume.restrict U) f
  have hfw : MemLp f 2 W.measure := W.memLp_iff.mpr hf.1
  have hfsub : MemLp (fun x => f x - c) 2 (volume.restrict U) := hf.1.sub (memLp_const c)
  have hm : 0 < (W.lower : ℝ) := by exact_mod_cast W.lower_pos
  have hG := W.integral_norm_sq_lower hf.2.1
  have hGE : (∫ x in U, ‖G x‖ ^ 2) ≤ (∫ x, ‖G x‖ ^ 2 ∂W.measure) / (W.lower : ℝ) := by
    apply (le_div_iff₀ hm).mpr
    simpa only [mul_comm] using hG
  calc
    _ ≤ ∫ x, (f x - c) ^ 2 ∂W.measure := FiniteMean.mean_minimizes W.measure hfw c
    _ ≤ (W.upper : ℝ) * ∫ x in U, (f x - c) ^ 2 := by
      simpa only [Real.norm_eq_abs, sq_abs] using W.integral_norm_sq_upper hfsub
    _ ≤ (W.upper : ℝ) * (((2 : ℝ) ^ d / 2) * L ^ 2 * ∫ x in U, ‖G x‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (cell_poincare ho hb hc hn hf hdiam) W.upper.coe_nonneg
    _ ≤ (W.upper : ℝ) * (((2 : ℝ) ^ d / 2) * L ^ 2 *
        ((∫ x, ‖G x‖ ^ 2 ∂W.measure) / (W.lower : ℝ))) := by
      apply mul_le_mul_of_nonneg_left _ W.upper.coe_nonneg
      exact mul_le_mul_of_nonneg_left hGE (by positivity)
    _ = _ := by ring

theorem weighted_subcell_poincare {K : Set (Space d)}
    (W : BoundedWeight (volume.restrict K)) (hUK : U ⊆ K)
    (ho : IsOpen U) (hb : Bornology.IsBounded U) (hc : Convex ℝ U) (hn : U.Nonempty)
    {f : Space d → ℝ} {G : Space d → Space d} (hf : HasH1Gradient U f G)
    {L : ℝ} (hdiam : ∀ x ∈ U, ∀ y ∈ U, dist x y ≤ L) :
    (∫ x in U, (f x - FiniteMean.mean (W.measure.restrict U) f) ^ 2 ∂W.measure) ≤
      ((W.upper : ℝ) / W.lower) * ((2 : ℝ) ^ d / 2) * L ^ 2 *
        ∫ x in U, ‖G x‖ ^ 2 ∂W.measure := by
  let P : Measure (Space d) → Prop := fun μ =>
    (∫ x, (f x - FiniteMean.mean μ f) ^ 2 ∂μ) ≤
      ((W.upper : ℝ) / W.lower) * ((2 : ℝ) ^ d / 2) * L ^ 2 * ∫ x, ‖G x‖ ^ 2 ∂μ
  have hp := weighted_cell_poincare (W.restrictDomain hUK) ho hb hc hn hf hdiam
  rw [W.restrictDomain_upper, W.restrictDomain_lower] at hp
  exact (congrArg P (W.measure_restrictDomain hUK ho.measurableSet)).mp hp

end HotSpots.ConvexDomain
