import HotSpots.Core.SpectralGap.CoreMixedPlateauMass
import HotSpots.Spectrum.Forms.CylinderMixedSpectrum

/-! Numerator and denominator estimates for the actual mixed Rayleigh test. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter

namespace HotSpots.CoreMixed

open Cylinder WeightedSobolev

variable {n : ℕ} {A ε : ℝ} {B : Set (Space n)} (ho : IsOpen B)
  (hb : Bornology.IsBounded B) (W : Weight (domain A B)) {a : Space n → ℝ}
  (hw : (fun z => (W.density z : ℝ)) =ᵐ[volume.restrict (domain A B)]
    ConditionalKernel.jointDensity ε a)
  (hA : 0 < A) (hc : Convex ℝ B) (hn : B.Nonempty)

include hw in
theorem test_energy_upper (ha : ∀ y ∈ B, 2 ≤ a y) :
    energy W (test hA ho hb hc hn W ε).val (test hA ho hb hc hn W ε).val ≤
      (∫ y in B, ConditionalKernel.gaussianFactor y) * moment A ε 2 (slope hA ε) := by
  rw [test_energy_moment ho hb W hw hA hc hn, ← integral_mul_const]
  apply integral_mono_ae (square_fiber_integrable ho hb W hw (slope_smooth hA ε).continuousOn)
    ((gaussianFactor_integrable hb).mul_const _)
  filter_upwards [ae_restrict_mem ho.measurableSet] with y hy
  exact mul_le_mul_of_nonneg_left (moment_le_baseline (ha y hy) (slope_smooth hA ε).continuousOn)
    (ConditionalKernel.gaussianFactor_pos y).le

include hw in
theorem test_norm_plateau_lower (hm : AEMeasurable a (volume.restrict B)) :
    (∫ y in B, (plateau a).indicator ConditionalKernel.gaussianFactor y) *
      moment A ε 2 (profile hA ε) ≤ ‖scalarMap W (test hA ho hb hc hn W ε).val‖ ^ 2 := by
  rw [test_scalar_norm_moment ho hb W hw hA hc hn, ← integral_mul_const]
  apply integral_mono_ae ((plateau_integrable hb hm).mul_const _)
    (square_fiber_integrable ho hb W hw (profile_smooth hA ε).continuousOn)
  filter_upwards [] with y
  by_cases hy : y ∈ plateau a
  · have he : a y = 2 := hy
    simp only [indicator_of_mem hy, he, le_refl]
  · simp only [indicator_of_notMem hy, zero_mul]
    exact mul_nonneg (ConditionalKernel.gaussianFactor_pos y).le (moment_nonneg _ _ _ _)

include hw in
theorem mixed_ground_mass_comparison (hm : AEMeasurable a (volume.restrict B))
    (ha : ∀ y ∈ B, 2 ≤ a y) :
    mixedValue hA ho hb hc hn W 0 * (∫ y in B, (plateau a).indicator ConditionalKernel.gaussianFactor y) ≤
      (∫ y in B, ConditionalKernel.gaussianFactor y) * baseline hA ε := by
  have hden := test_norm_plateau_lower ho hb W hw hA hc hn hm
  have hnum := test_energy_upper ho hb W hw hA hc hn ha
  have hr := mixed_ground_lower_bound hA ho hb hc hn W (test hA ho hb hc hn W ε)
  have hpos := mixed_ground_positive hA ho hb hc hn W
  have h := ((mul_le_mul_of_nonneg_left hden hpos.le).trans hr).trans hnum
  have he : (mixedValue hA ho hb hc hn W 0 *
      ∫ y in B, (plateau a).indicator ConditionalKernel.gaussianFactor y) *
      moment A ε 2 (profile hA ε) ≤
      ((∫ y in B, ConditionalKernel.gaussianFactor y) * baseline hA ε) *
        moment A ε 2 (profile hA ε) := by
    calc
      _ = mixedValue hA ho hb hc hn W 0 *
          ((∫ y in B, (plateau a).indicator ConditionalKernel.gaussianFactor y) *
            moment A ε 2 (profile hA ε)) := by ring
      _ ≤ (∫ y in B, ConditionalKernel.gaussianFactor y) * moment A ε 2 (slope hA ε) := h
      _ = _ := by rw [baseline_moment_energy]; ring
  exact (mul_le_mul_iff_left₀ (profile_moment_positive hA ε)).mp he

end HotSpots.CoreMixed
