import HotSpots.Foundations.CompactSupportedParameterIntegral
import HotSpots.Foundations.ClassicalH1Gradient
import HotSpots.Foundations.WeightedSobolev

/-! Weighted integral control under an inward homothety, using the actual
density and the Lipschitz bound of its potential. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology NNReal

namespace HotSpots.ConvexDomain
open WeightedSobolev
variable {d : ℕ} {D : Set (Space d)} (W : Weight D)
  (ho : IsOpen D) (hb : Bornology.IsBounded D) (hc : Convex ℝ D)

include ho hb hc in
theorem weighted_homothety_integral_le {a : Space d} (ha : a ∈ D)
    {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    {f : Space d → ℝ} (hf : Continuous f) (hp : ∀ x, 0 ≤ f x)
    {B : ℝ} (hB : 0 ≤ B)
    (hw : ∀ᵐ x ∂volume.restrict D, (W.density x : ℝ) ≤
      B * (W.density (homothety a t x) : ℝ)) :
    (∫ x, f (homothety a t x) ∂W.measure) ≤
      B * jacobian d t * ∫ x, f x ∂W.measure := by
  let : IsFiniteMeasure (volume.restrict D) := ⟨by simpa using hb.measure_lt_top (μ := volume)⟩
  let g : Space d → ℝ := fun x => (W.density x : ℝ) * f x
  have hfi : Integrable f (volume.restrict D) :=
    (bounded_continuous_memLp ho hb hf.continuousOn).integrable (by norm_num)
  have hg : Integrable g (volume.restrict D) := hfi.bdd_mul
    W.measurable.coe_nnreal_real.aestronglyMeasurable
    (W.upper_bound.mono fun x hx => by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (W.density x).coe_nonneg] using!
        (show (W.density x : ℝ) ≤ W.upper from by exact_mod_cast hx))
  have hmap : Integrable g
      (Measure.map (homothety a t) (volume.restrict (homothety a t ⁻¹' D))) := by
    rw [map_homothety_restrict a ht.ne']
    exact hg.smul_measure ENNReal.ofReal_ne_top
  have hcomp : Integrable (g ∘ homothety a t) (volume.restrict (homothety a t ⁻¹' D)) :=
    hmap.comp_measurable (homothety_continuous a t).measurable
  have hpres : D ⊆ homothety a t ⁻¹' D := fun x hx => homothety_mem hc ha hx ht.le ht1
  have hcompD := hcomp.mono_measure (Measure.restrict_mono_set volume hpres)
  have hnonneg : ∀ x, 0 ≤ g (homothety a t x) := fun x =>
    mul_nonneg (W.density _).coe_nonneg (hp _)
  rw [W.integral_density, W.integral_density]
  simp only [smul_eq_mul]
  calc
    _ ≤ ∫ x in D, B * g (homothety a t x) := by
      apply integral_mono_of_nonneg (Eventually.of_forall fun x =>
        mul_nonneg (W.density x).coe_nonneg (hp _)) (hcompD.const_mul B)
      filter_upwards [hw] with x hx
      simpa only [g, Function.comp_def, mul_assoc] using! mul_le_mul_of_nonneg_right hx (hp _)
    _ = B * ∫ x in D, g (homothety a t x) := integral_const_mul _ _
    _ ≤ B * ∫ x in homothety a t ⁻¹' D, g (homothety a t x) :=
      mul_le_mul_of_nonneg_left
        (integral_mono_measure (Measure.restrict_mono_set volume hpres)
          (Eventually.of_forall hnonneg) hcomp) hB
    _ = B * jacobian d t * ∫ x in D, (W.density x : ℝ) * f x := by
      rw [integral_homothety_preimage a ht.ne']
      simp only [smul_eq_mul, mul_assoc, g]

theorem homothety_distance {a x : Space d} {t : ℝ} (ht : t ≤ 1) :
    dist x (homothety a t x) = (1 - t) * ‖x - a‖ := by
  rw [dist_eq_norm]
  have he : x - homothety a t x = (1 - t) • (x - a) := by
    unfold homothety
    module
  rw [he, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht)]

include ho hc in
theorem potential_homothety_density_le
    {U : Space d → ℝ} {L : ℝ≥0} (hL : LipschitzOnWith L U D)
    (hw : ∀ᵐ x ∂volume.restrict D, (W.density x : ℝ) = Real.exp (-U x))
    {a : Space d} (ha : a ∈ D) {R : ℝ} (hR : ∀ x ∈ D, ‖x - a‖ ≤ R)
    {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    ∀ᵐ x ∂volume.restrict D, (W.density x : ℝ) ≤
      Real.exp ((L : ℝ) * R * (1 - t)) * (W.density (homothety a t x) : ℝ) := by
  have hpres : MapsTo (homothety a t) D D := fun x hx => homothety_mem hc ha hx ht.le ht1
  have hwA := homothety_congr_ae a ht.ne' hpres hw
  filter_upwards [hw, hwA, ae_restrict_mem ho.measurableSet] with x hx hAx hxD
  change (W.density (homothety a t x) : ℝ) = Real.exp (-U (homothety a t x)) at hAx
  rw [hx, hAx, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hh := hL.dist_le_mul x hxD (homothety a t x) (hpres hxD)
  rw [Real.dist_eq, homothety_distance ht1] at hh
  have hdist := mul_le_mul_of_nonneg_left (hR x hxD)
    (mul_nonneg L.coe_nonneg (sub_nonneg.mpr ht1))
  have hneg := neg_le_abs (U x - U (homothety a t x))
  nlinarith

include ho hb hc in
theorem potential_homothety_integral_le
    {U : Space d → ℝ} {L : ℝ≥0} (hL : LipschitzOnWith L U D)
    (hw : ∀ᵐ x ∂volume.restrict D, (W.density x : ℝ) = Real.exp (-U x))
    {a : Space d} (ha : a ∈ D) {R : ℝ} (hR : ∀ x ∈ D, ‖x - a‖ ≤ R)
    {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    {f : Space d → ℝ} (hf : Continuous f) (hp : ∀ x, 0 ≤ f x) :
    (∫ x, f (homothety a t x) ∂W.measure) ≤
      Real.exp ((L : ℝ) * R * (1 - t)) * (t ^ d)⁻¹ * ∫ x, f x ∂W.measure := by
  have h := weighted_homothety_integral_le W ho hb hc ha ht ht1 hf hp
    (Real.exp_pos _).le (potential_homothety_density_le W ho hc hL hw ha hR ht ht1)
  simpa only [jacobian, abs_of_pos (inv_pos.mpr (pow_pos ht _))] using h

end HotSpots.ConvexDomain
