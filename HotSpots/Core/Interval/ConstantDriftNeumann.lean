import HotSpots.Core.Interval.ConstantDriftFlux
import HotSpots.Core.Interval.ConstantDriftModes

/-! Classification of every positive classical Neumann eigenvalue for a
constant drift, using the explicit solutions and proved Cauchy uniqueness. -/

noncomputable section
set_option autoImplicit false
open Set
open scoped ContDiff

namespace HotSpots.ConstantDrift

open RealLine

theorem model_right_neumann {A μ c : ℝ} (hA : 0 < A) {f g : ℝ → ℝ}
    (d : ClassicalFlux A μ (weight c) f g)
    (hne : ∃ t ∈ Icc 0 A, d.value t ≠ 0) (h0 : d.flux 0 = 0) (hEnd : d.flux A = 0)
    (F : ℝ → ℝ) (hF : ContDiff ℝ 2 F)
    (hEq : ∀ t ∈ Icc 0 A, -deriv (deriv F) t + 2 * c * deriv F t = μ * F t)
    (hF0 : F 0 = 1) (hd0 : deriv F 0 = 0) : deriv F A = 0 := by
  let e := fluxOfGlobal c F hF hEq
  obtain ⟨r, hr⟩ := e.proportional_neumann d (weight_smooth c).continuous.continuousOn
    (fun t _ => weight_pos c t)
    ⟨0, ⟨le_rfl, hA.le⟩, by change F 0 ≠ 0; rw [hF0]; norm_num⟩
    (by change weight c 0 * deriv F 0 = 0; rw [hd0, mul_zero]) h0
  have hrne : r ≠ 0 := by
    intro hz
    obtain ⟨t, ht, hne⟩ := hne
    have h := (hr t ht).1
    rw [hz, zero_mul] at h
    exact hne h
  have h := (hr A ⟨hA.le, le_rfl⟩).2
  change d.flux A = r * (weight c A * deriv F A) at h
  rw [hEnd] at h
  exact (mul_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_left hrne)).resolve_left
    (weight_pos c A).ne'

theorem positive_neumann_classification {A μ c : ℝ} (hA : 0 < A) (hc : 0 < c)
    (hμ : 0 < μ) {f g : ℝ → ℝ} (d : ClassicalFlux A μ (weight c) f g)
    (hne : ∃ t ∈ Icc 0 A, d.value t ≠ 0) (h0 : d.flux 0 = 0) (hEnd : d.flux A = 0) :
    ∃ j : ℕ, 0 < j ∧ μ = c ^ 2 + ((j : ℝ) * Real.pi / A) ^ 2 := by
  rcases lt_trichotomy μ (c ^ 2) with hlt | heq | hgt
  · let q := Real.sqrt (c ^ 2 - μ)
    have hq : 0 < q := Real.sqrt_pos.mpr (sub_pos.mpr hlt)
    have hsq : q ^ 2 = c ^ 2 - μ := Real.sq_sqrt (sub_pos.mpr hlt).le
    have hval : c ^ 2 - q ^ 2 = μ := by linarith
    have hmodel := model_right_neumann hA d hne h0 hEnd (hyperMode c q 1 (-c / q))
      ((hyperMode_smooth c q 1 (-c / q)).of_le (by exact WithTop.coe_le_coe.mpr le_top))
      (fun t _ => by rw [← hval]; exact hyperMode_equation c q 1 (-c / q) t)
      (hyperMode_zero c q 1 (-c / q))
      (by rw [neumann_hyper_deriv c q 0 hq.ne']; simp)
    rw [neumann_hyper_deriv c q A hq.ne', hval] at hmodel
    have hp := mul_pos (mul_pos (Real.exp_pos (c * A)) (div_pos hμ hq))
      (Real.sinh_pos_iff.mpr (mul_pos hq hA))
    exfalso
    linarith
  · have hmodel := model_right_neumann hA d hne h0 hEnd (affineMode c 1 (-c))
      ((affineMode_smooth c 1 (-c)).of_le (by exact WithTop.coe_le_coe.mpr le_top))
      (fun t _ => by rw [heq]; exact affineMode_equation c 1 (-c) t)
      (affineMode_zero c 1 (-c))
      (by rw [neumann_affine_deriv]; simp)
    rw [neumann_affine_deriv] at hmodel
    have hp := mul_pos (mul_pos (Real.exp_pos (c * A)) (sq_pos_of_pos hc)) hA
    exfalso
    linarith
  · let q := Real.sqrt (μ - c ^ 2)
    have hq : 0 < q := Real.sqrt_pos.mpr (sub_pos.mpr hgt)
    have hsq : q ^ 2 = μ - c ^ 2 := Real.sq_sqrt (sub_pos.mpr hgt).le
    have hval : c ^ 2 + q ^ 2 = μ := by linarith
    have hmodel := model_right_neumann hA d hne h0 hEnd (trigMode c q 1 (-c / q))
      ((trigMode_smooth c q 1 (-c / q)).of_le (by exact WithTop.coe_le_coe.mpr le_top))
      (fun t _ => by rw [← hval]; exact trigMode_equation c q 1 (-c / q) t)
      (trigMode_zero c q 1 (-c / q))
      (by rw [neumann_trig_deriv c q 0 hq.ne']; simp)
    rw [neumann_trig_deriv c q A hq.ne', hval, neg_eq_zero] at hmodel
    have hs : Real.sin (q * A) = 0 := (mul_eq_zero.mp hmodel).resolve_left
      (mul_pos (Real.exp_pos _) (div_pos hμ hq)).ne'
    obtain ⟨j, hj⟩ := Real.sin_eq_zero_iff.mp hs
    have hjR : (0 : ℝ) < j := (mul_pos_iff_of_pos_right Real.pi_pos).mp
      (hj.symm ▸ mul_pos hq hA)
    have hjpos : (0 : ℤ) < j := by exact_mod_cast hjR
    refine ⟨j.toNat, by omega, ?_⟩
    have hjcast : (j.toNat : ℝ) = j := by
      exact_mod_cast Int.toNat_of_nonneg hjpos.le
    have hqeq : q = (j.toNat : ℝ) * Real.pi / A := by
      rw [hjcast]
      exact (eq_div_iff hA.ne').mpr hj.symm
    rw [← hval, hqeq]

theorem neumann_mode_exists {A c : ℝ} (hA : 0 < A) (j : ℕ) (hj : 0 < j) :
    ∃ F : ℝ → ℝ, ContDiff ℝ ∞ F ∧ F 0 = 1 ∧ deriv F 0 = 0 ∧ deriv F A = 0 ∧
      ∀ t : ℝ, -deriv (deriv F) t + 2 * c * deriv F t =
        (c ^ 2 + ((j : ℝ) * Real.pi / A) ^ 2) * F t := by
  let q := (j : ℝ) * Real.pi / A
  have hq : 0 < q := div_pos (mul_pos (by exact_mod_cast hj) Real.pi_pos) hA
  refine ⟨trigMode c q 1 (-c / q), trigMode_smooth c q 1 (-c / q),
    trigMode_zero c q 1 (-c / q), ?_, ?_, trigMode_equation c q 1 (-c / q)⟩
  · rw [neumann_trig_deriv c q 0 hq.ne']
    simp
  · rw [neumann_trig_deriv c q A hq.ne']
    have hqA : q * A = (j : ℝ) * Real.pi := div_mul_cancel₀ _ hA.ne'
    rw [hqA, Real.sin_nat_mul_pi, mul_zero, neg_zero]

theorem neumann_zero_constant {A c : ℝ} (_hA : 0 < A) {f g : ℝ → ℝ}
    (d : ClassicalFlux A 0 (weight c) f g) (h0 : d.flux 0 = 0) :
    ∀ t ∈ Icc 0 A, d.value t = d.value 0 := by
  let e := fluxOfGlobal c (fun _ => d.value 0) contDiff_const (A := A) (μ := 0)
    (fun t _ => by simp)
  have he := d.eq_of_initial e (weight_smooth c).continuous.continuousOn
    (fun t _ => weight_pos c t) rfl
    (by change d.flux 0 = weight c 0 * deriv (fun _ : ℝ => d.value 0) 0; simpa using h0)
  exact fun t ht => (he t ht).1

end HotSpots.ConstantDrift
