import HotSpots.Wings.Confinement.WingMassDecomposition

/-! Fubini bounds the actual right wing mass by its transverse volume times the Gaussian tail. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter Metric
open scoped NNReal

namespace HotSpots.Wing

variable {n : ℕ} {c m : ℝ} (hc : 0 ≤ c) (hm : 0 < m)
  (hM : ∀ y : Space n, ‖y‖ ≤ 3 * Real.sqrt n → 4 * excessSum c y ≤ m ^ 2)

include hc hm hM in
theorem density_right_gaussian (E : Space (n + 1) → ℝ) {ell x : ℝ} (hell : 0 < ell) (hx : 4 ≤ x)
    {y : Space n} (hy : y ∈ ball 0 (2 * Real.sqrt n)) :
    density E c m ell (Cylinder.point n (x, y)) ≤ gaussianKernel ell (x - 4) := by
  have hy2 := mem_ball_zero_iff.mp hy
  have hy3 : ‖y‖ ≤ 3 * Real.sqrt n := by linarith [Real.sqrt_nonneg (n : ℝ)]
  have hr := radial_bounds hc hm (hM y hy3)
  have h := productPotential_lower (E := fun p => E (Cylinder.point n p)) hell.le
    (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) hr.1) hr.2 (sub_nonneg.mpr hx)
  rw [show 4 + (x - 4) = x by ring] at h
  rw [density, potential_point, gaussianKernel]
  apply Real.exp_le_exp.mpr
  calc
    _ ≤ -(ell * (x - 4) ^ 2 / 2) := neg_le_neg h
    _ = _ := by ring

include hc hm hM in
theorem rightMass_bound (hn : 0 < n) {E : Space (n + 1) → ℝ} {K : ℝ≥0} (hE : LipschitzWith K E)
    {ell : ℝ} (hell : 0 < ell) :
    rightMass E c m ell ≤ 3 * volume.real (ball (0 : Space n) (2 * Real.sqrt n)) / Real.sqrt ell := by
  let : IsFiniteMeasure (volume.restrict (ball (0 : Space n) (2 * Real.sqrt n))) :=
    ⟨by simpa using (isBounded_ball (x := (0 : Space n)) (r := 2 * Real.sqrt n)).measure_lt_top (μ := volume)⟩
  have hf := (density_integrable hc hm hM hn hE ell).mono_set (right_subset_domain hm)
  have hp := (Cylinder.point_slab_restrict 4 (4 + length m)
    (ball (0 : Space n) (2 * Real.sqrt n))).integrable_comp_of_integrable hf
  have hg := (gaussianKernel_integrable hell).comp_sub_right (4 : ℝ)
  calc
    _ = ∫ y in ball (0 : Space n) (2 * Real.sqrt n),
        ∫ x in Ioo 4 (4 + length m), density E c m ell (Cylinder.point n (x, y)) :=
      Cylinder.slab_integral_fibers hf
    _ ≤ ∫ _y in ball (0 : Space n) (2 * Real.sqrt n), (3 / Real.sqrt ell) := by
      apply integral_mono_ae (Cylinder.slab_fiber_integral_integrable hf) (integrable_const _)
      filter_upwards [ae_restrict_mem (μ := volume) (s := ball (0 : Space n) (2 * Real.sqrt n)) measurableSet_ball,
        hp.prod_left_ae] with y hy hiy
      calc
        _ ≤ ∫ x in Ioo 4 (4 + length m), gaussianKernel ell (x - 4) :=
          setIntegral_mono_on hiy hg.integrableOn measurableSet_Ioo
            (fun x hx => density_right_gaussian hc hm hM E hell hx.1.le hy)
        _ ≤ ∫ x : ℝ, gaussianKernel ell (x - 4) :=
          setIntegral_le_integral hg (Eventually.of_forall fun _ => (Real.exp_pos _).le)
        _ = ∫ x : ℝ, gaussianKernel ell x := integral_sub_right_eq_self _ _
        _ ≤ 3 / Real.sqrt ell := gaussianKernel_integral_bound hell
    _ = _ := by simp only [integral_const, measureReal_def, Measure.restrict_apply_univ, smul_eq_mul]; ring

end HotSpots.Wing
