import HotSpots.Wings.Confinement.WingRightMassBound

/-! The exact wing normalization error and convergence to the positive core mass. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter Metric
open scoped NNReal Topology

namespace HotSpots.Wing

variable {n : ℕ} {c m : ℝ} (hc : 0 ≤ c) (hm : 0 < m)
  (hM : ∀ y : Space n, ‖y‖ ≤ 3 * Real.sqrt n → 4 * excessSum c y ≤ m ^ 2)
  (hn : 0 < n) {E : Space (n + 1) → ℝ} {K : ℝ≥0} (hE : LipschitzWith K E)
  (he : ∀ z, E (Cylinder.reflection n z) = E z)
  (hP : ∀ z ∈ CorePotential.core n, 0 ≤ E z)

include hc hm hM hn hE he hP

theorem normalization_error {ell : ℝ} (hell : 0 < ell) :
    0 ≤ normalization E c m ell - coreNormalization E ∧
      normalization E c m ell - coreNormalization E ≤
        6 * volume.real (ball (0 : Space n) (2 * Real.sqrt n)) / Real.sqrt ell := by
  rw [normalization_sub_core_eq_twice he hP hm (density_integrable hc hm hM hn hE ell)]
  refine ⟨mul_nonneg (by norm_num) (rightMass_nonneg E c m ell), ?_⟩
  calc
    _ ≤ 2 * (3 * volume.real (ball (0 : Space n) (2 * Real.sqrt n)) / Real.sqrt ell) :=
      mul_le_mul_of_nonneg_left (rightMass_bound hc hm hM hn hE hell) (by norm_num)
    _ = _ := by ring

theorem normalization_tendsto : Tendsto (normalization E c m) atTop (𝓝 (coreNormalization E)) := by
  have hb : Tendsto (fun ell : ℝ => 6 * volume.real (ball (0 : Space n) (2 * Real.sqrt n)) / Real.sqrt ell)
      atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero, Function.comp_def] using
      (tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop).const_mul
        (6 * volume.real (ball (0 : Space n) (2 * Real.sqrt n)))
  have hevent : ∀ᶠ ell : ℝ in atTop, 0 ≤ normalization E c m ell - coreNormalization E ∧
      normalization E c m ell - coreNormalization E ≤
        6 * volume.real (ball (0 : Space n) (2 * Real.sqrt n)) / Real.sqrt ell :=
    (eventually_gt_atTop 0).mono (fun ell hell => normalization_error hc hm hM hn hE he hP hell)
  have hd : Tendsto (fun ell => normalization E c m ell - coreNormalization E) atTop (𝓝 0) :=
    squeeze_zero' (hevent.mono fun _ h => h.1) (hevent.mono fun _ h => h.2) hb
  simpa only [sub_add_cancel, zero_add] using hd.add_const (coreNormalization E)

end HotSpots.Wing
