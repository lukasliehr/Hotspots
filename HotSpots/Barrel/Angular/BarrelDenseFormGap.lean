import HotSpots.Barrel.Angular.BarrelDenseFormProjection
import HotSpots.Barrel.Angular.BarrelSmoothAngularGap

/-! The full angular gap under the proposition's stated density premise. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology ENNReal

namespace HotSpots.Barrel

open WeightedSobolev

variable {k p : ℕ} [NeZero p] (hp : 0 < p) {D : Set (Space k)} (W : BaseWeight D)
  (ho : IsOpen D) {R : Space k → ℝ} (hR : ContinuousOn R (closure D))
  (hb : Bornology.IsBounded D) (hd : SmoothGraphDensity (W.onBarrel p ho hR))

theorem angularDenseFormProjection_gap_mul (u : graph (W.onBarrel p ho hR))
    {Rstar : ℝ} (hbound : ∀ x ∈ D, R x ≤ Rstar) :
    ((p : ℝ) - 1) * ‖scalarMap (W.onBarrel p ho hR) (u - angularDenseFormProjection hp W ho hR hb hd u)‖ ^ 2 ≤
      Rstar ^ 2 * ‖gradientMap (W.onBarrel p ho hR) (u - angularDenseFormProjection hp W ho hR hb hd u)‖ ^ 2 := by
  by_cases hp₂ : 2 ≤ p
  · let V := W.onBarrel p ho hR
    let P := angularDenseFormProjection hp W ho hR hb hd
    obtain ⟨f, hf, hsm, ht⟩ := hd u
    have hs : Continuous (fun v : graph V => ((p : ℝ) - 1) * ‖scalarMap V (v - P v)‖ ^ 2) := by fun_prop
    have hv : Continuous (fun v : graph V => Rstar ^ 2 * ‖gradientMap V (v - P v)‖ ^ 2) := by fun_prop
    apply le_of_tendsto_of_tendsto ((hs.tendsto _).comp ht) ((hv.tendsto _).comp ht)
    apply Eventually.of_forall
    intro i
    change ((p : ℝ) - 1) * ‖scalarMap V (ofHasH1Gradient V (hf i) - P (ofHasH1Gradient V (hf i)))‖ ^ 2 ≤ _
    dsimp only [P]
    simp only [map_sub]
    exact smooth_angular_gap hp ho hR W.measurable_ennDensity hp₂ ((hsm i).1.of_le (by simp))
      (scalarMap V (ofHasH1Gradient V (hf i))) (gradientMap V (ofHasH1Gradient V (hf i)))
      (scalar_ofHasH1Gradient V (hf i)) (gradient_ofHasH1Gradient V (hf i)) hbound
  · have hp₁ : p = 1 := by omega
    have he : (p : ℝ) - 1 = 0 := by rw [hp₁]; norm_num
    exact (mul_eq_zero_of_left he _).le.trans (mul_nonneg (sq_nonneg _) (sq_nonneg _))

theorem angularDenseFormProjection_gap (u : graph (W.onBarrel p ho hR))
    {Rstar : ℝ} (hRstar : 0 < Rstar) (hbound : ∀ x ∈ D, R x ≤ Rstar) :
    ((p : ℝ) - 1) / Rstar ^ 2 *
      ‖scalarMap (W.onBarrel p ho hR) (u - angularDenseFormProjection hp W ho hR hb hd u)‖ ^ 2 ≤
      energy (W.onBarrel p ho hR) (u - angularDenseFormProjection hp W ho hR hb hd u)
        (u - angularDenseFormProjection hp W ho hR hb hd u) := by
  rw [energy, real_inner_self_eq_norm_sq, div_mul_eq_mul_div]
  apply (div_le_iff₀ (sq_pos_of_pos hRstar)).mpr
  simpa only [mul_comm] using angularDenseFormProjection_gap_mul hp W ho hR hb hd u hbound

end HotSpots.Barrel
