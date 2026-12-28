import HotSpots.Barrel.RadialSpectrum.L2VectorMultiplier
import HotSpots.Barrel.RadialSpectrum.BarrelRadialRestriction

/-! Multiplication by the normalized radius is a contraction on the
actual product profile L2 space. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.Barrel

variable {α : Type*} [MeasurableSpace α] (μ : Measure α) {p : ℕ} [NeZero p] (hp : 0 < p)

include hp in
theorem unitRadius_bound : ∀ᵐ q ∂μ.prod (beta p), ‖q.2‖ ≤ (1 : ℝ) := by
  filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := μ) (ν := beta p)).ae (beta_ae_mem hp)] with q hq
  rw [Real.norm_eq_abs, abs_of_pos hq.1]
  exact hq.2.le

def unitRadiusMultiplier : Lp ℝ 2 (μ.prod (beta p)) →L[ℝ] Lp ℝ 2 (μ.prod (beta p)) :=
  L2VectorMultiplier.map Prod.snd measurable_snd.aestronglyMeasurable zero_le_one (unitRadius_bound μ hp)

theorem unitRadiusMultiplier_ae (B : Lp ℝ 2 (μ.prod (beta p))) :
    unitRadiusMultiplier μ hp B =ᵐ[μ.prod (beta p)] (fun q => q.2 * B q) := by
  filter_upwards [L2VectorMultiplier.map_ae Prod.snd measurable_snd.aestronglyMeasurable zero_le_one
    (unitRadius_bound μ hp) B] with q hq
  refine hq.trans ?_
  exact mul_comm _ _

theorem unitRadiusMultiplier_norm_le (B : Lp ℝ 2 (μ.prod (beta p))) : ‖unitRadiusMultiplier μ hp B‖ ≤ ‖B‖ := by
  have h := L2VectorMultiplier.map_norm_le (μ := μ.prod (beta p)) (E := ℝ)
    Prod.snd measurable_snd.aestronglyMeasurable zero_le_one (unitRadius_bound μ hp) B
  simpa only [unitRadiusMultiplier, one_mul] using h

theorem unitRadiusMultiplier_norm_sq (B : Lp ℝ 2 (μ.prod (beta p))) :
    ‖unitRadiusMultiplier μ hp B‖ ^ 2 = ∫ q, q.2 ^ 2 * B q ^ 2 ∂μ.prod (beta p) := by
  rw [BoundedWeight.l2_norm_sq_integral]
  apply integral_congr_ae
  filter_upwards [unitRadiusMultiplier_ae μ hp B] with q hq
  rw [hq, Real.norm_eq_abs, sq_abs, mul_pow]

include hp in
theorem unitRadius_energy_integrable (B : Lp ℝ 2 (μ.prod (beta p))) :
    Integrable (fun q => q.2 ^ 2 * B q ^ 2) (μ.prod (beta p)) := by
  apply (Lp.memLp (unitRadiusMultiplier μ hp B)).integrable_sq.congr
  filter_upwards [unitRadiusMultiplier_ae μ hp B] with q hq
  rw [hq, mul_pow]

end HotSpots.Barrel
