import HotSpots.Heat.Ultracontractivity.HeatTwoInfinity

/-! Optimizing the heat estimate on an entire eigenspace. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory
open scoped NNReal ENNReal

namespace HotSpots.Nash

theorem eigen_time_pos {d ν : ℝ} (hd : 0 < d) (hν : 0 ≤ ν) :
    0 < d / (4 * (ν + 1)) := by positivity

theorem eigen_heat_constant {d C ν : ℝ} (hd : 0 < d) (hC : 0 < C) (hν : 0 ≤ ν) :
    (d * C / 4) ^ (d / 4) * Real.exp ((ν + 1) * (d / (4 * (ν + 1)))) *
      (d / (4 * (ν + 1))) ^ (-d / 4) =
      (Real.exp 1 * C * (ν + 1)) ^ (d / 4) := by
  have hl : 0 < ν + 1 := by positivity
  have ht := eigen_time_pos hd hν
  have he : (ν + 1) * (d / (4 * (ν + 1))) = d / 4 := by
    field_simp
  rw [he, show -d / 4 = -(d / 4) by ring, Real.rpow_neg_eq_inv_rpow]
  rw [show Real.exp (d / 4) = (Real.exp 1) ^ (d / 4) by
    simpa only [one_mul] using Real.exp_mul 1 (d / 4)]
  rw [← Real.mul_rpow (by positivity : 0 ≤ d * C / 4) (Real.exp_pos 1).le]
  rw [← Real.mul_rpow (by positivity : 0 ≤ d * C / 4 * Real.exp 1) (inv_pos.mpr ht).le]
  congr 1
  field_simp

theorem undo_heat_factor (d C ν t z : ℝ) :
    Real.exp (ν * t) * ((d * C / 4) ^ (d / 4) * Real.exp t * t ^ (-d / 4) * z) =
      (d * C / 4) ^ (d / 4) * Real.exp ((ν + 1) * t) * t ^ (-d / 4) * z := by
  calc
    _ = (d * C / 4) ^ (d / 4) * (Real.exp (ν * t) * Real.exp t) * t ^ (-d / 4) * z := by ring
    _ = _ := by rw [← Real.exp_add, show ν * t + t = (ν + 1) * t by ring]

end HotSpots.Nash

namespace HotSpots.OrderL2

theorem eigen_ae_norm_bound_of_heat {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (T : ℝ≥0 → Lp ℝ 2 μ → Lp ℝ 2 μ) (f : Lp ℝ 2 μ)
    {d C ν : ℝ} (hd : 0 < d) (hC : 0 < C) (hν : 0 ≤ ν)
    (heigen : ∀ t, T t f = Real.exp (-ν * (t : ℝ)) • f)
    (hheat : ∀ t : ℝ≥0, 0 < t → ∀ᵐ x ∂μ, ‖T t f x‖ ≤
      (d * C / 4) ^ (d / 4) * Real.exp (t : ℝ) * (t : ℝ) ^ (-d / 4) * ‖f‖) :
    ∀ᵐ x ∂μ, ‖f x‖ ≤ (Real.exp 1 * C * (ν + 1)) ^ (d / 4) * ‖f‖ := by
  let t : ℝ≥0 := ⟨d / (4 * (ν + 1)), (Nash.eigen_time_pos hd hν).le⟩
  have ht : 0 < t := Nash.eigen_time_pos hd hν
  have h := hheat t ht
  rw [heigen] at h
  filter_upwards [h, Lp.coeFn_smul (Real.exp (-ν * (t : ℝ))) f] with x hx he
  rw [he, Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at hx
  have hcancel : Real.exp (ν * (t : ℝ)) * Real.exp (-ν * (t : ℝ)) = 1 := by
    rw [← Real.exp_add, show ν * (t : ℝ) + -ν * (t : ℝ) = 0 by ring, Real.exp_zero]
  calc
    ‖f x‖ = Real.exp (ν * (t : ℝ)) * (Real.exp (-ν * (t : ℝ)) * ‖f x‖) := by
      rw [← mul_assoc, hcancel, one_mul]
    _ ≤ Real.exp (ν * (t : ℝ)) *
        ((d * C / 4) ^ (d / 4) * Real.exp (t : ℝ) * (t : ℝ) ^ (-d / 4) * ‖f‖) :=
      mul_le_mul_of_nonneg_left hx (Real.exp_pos _).le
    _ = (d * C / 4) ^ (d / 4) * Real.exp ((ν + 1) * (t : ℝ)) *
        (t : ℝ) ^ (-d / 4) * ‖f‖ := Nash.undo_heat_factor d C ν t ‖f‖
    _ = _ := by rw [show (t : ℝ) = d / (4 * (ν + 1)) from rfl, Nash.eigen_heat_constant hd hC hν]

end HotSpots.OrderL2
