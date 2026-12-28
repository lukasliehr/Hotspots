import HotSpots.Heat.Ultracontractivity.NashScalarDecay
import HotSpots.Definitions

/-! Damping and exact real-power constants in the Nash heat estimate. -/

noncomputable section
set_option autoImplicit false

namespace HotSpots.Nash

theorem damped_nash {α C H t X E : ℝ} (hα : 0 < α) (hC : 0 < C) (hH : 0 < H)
    (ht : 0 ≤ t) (hX : 0 ≤ X)
    (hN : X ^ (1 + α) ≤ C * (E + X) * H ^ (2 * α)) :
    (2 / (C * H ^ (2 * α))) * (Real.exp (-2 * t) * X) ^ (1 + α) ≤
      2 * Real.exp (-2 * t) * (E + X) := by
  have hden : 0 < C * H ^ (2 * α) := mul_pos hC (Real.rpow_pos_of_pos hH _)
  have hp : (Real.exp (-2 * t) * X) ^ (1 + α) ≤ Real.exp (-2 * t) * X ^ (1 + α) := by
    rw [Real.mul_rpow (Real.exp_pos _).le hX]
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hX _)
    rw [← Real.exp_mul]
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg ht hα.le]
  calc
    _ ≤ (2 / (C * H ^ (2 * α))) * (Real.exp (-2 * t) * (C * (E + X) * H ^ (2 * α))) :=
      mul_le_mul_of_nonneg_left (hp.trans (mul_le_mul_of_nonneg_left hN (Real.exp_pos _).le))
        (by positivity)
    _ = _ := by field_simp

theorem decay_constant {α C H t : ℝ} (hα : 0 < α) (hC : 0 < C) (hH : 0 < H) (ht : 0 < t) :
    (α * (2 / (C * H ^ (2 * α))) * t) ^ (-1 / α) =
      (C / (2 * α)) ^ (1 / α) * t ^ (-1 / α) * H ^ 2 := by
  have hA : 0 < C / (2 * α) := by positivity
  have hbase : α * (2 / (C * H ^ (2 * α))) * t =
      ((C / (2 * α)) * t⁻¹ * H ^ (2 * α))⁻¹ := by
    field_simp
  rw [hbase, ← Real.rpow_neg_eq_inv_rpow,
    show -(-1 / α) = 1 / α by ring,
    Real.mul_rpow (mul_nonneg hA.le (inv_nonneg.mpr ht.le)) (Real.rpow_nonneg hH.le _),
    Real.mul_rpow hA.le (inv_nonneg.mpr ht.le),
    ← Real.rpow_neg_eq_inv_rpow t (1 / α), ← Real.rpow_mul hH.le,
    show (2 * α) * (1 / α) = 2 by field_simp]
  norm_num [neg_div]

theorem root_power_sq {α x : ℝ} (hα : 0 < α) (hx : 0 ≤ x) :
    (x ^ (1 / (2 * α))) ^ 2 = x ^ (1 / α) := by
  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hx]
  congr 1
  field_simp
  norm_num

theorem negative_root_power_sq {α x : ℝ} (hα : 0 < α) (hx : 0 ≤ x) :
    (x ^ (-1 / (2 * α))) ^ 2 = x ^ (-1 / α) := by
  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hx]
  congr 1
  field_simp
  norm_num

theorem norm_of_damped_decay {α C H t z : ℝ} (hα : 0 < α) (hC : 0 < C) (hH : 0 < H)
    (ht : 0 < t) (hz : 0 ≤ z)
    (hdecay : Real.exp (-2 * t) * z ^ 2 ≤ (α * (2 / (C * H ^ (2 * α))) * t) ^ (-1 / α)) :
    z ≤ (C / (2 * α)) ^ (1 / (2 * α)) * Real.exp t * t ^ (-1 / (2 * α)) * H := by
  have hA : 0 < C / (2 * α) := by positivity
  have he : Real.exp (-2 * t) * (Real.exp t) ^ 2 = 1 := by
    rw [pow_two, ← Real.exp_add, ← Real.exp_add]
    convert Real.exp_zero using 1
    congr 1
    ring
  have hsq : Real.exp (-2 * t) *
      ((C / (2 * α)) ^ (1 / (2 * α)) * Real.exp t * t ^ (-1 / (2 * α)) * H) ^ 2 =
        (C / (2 * α)) ^ (1 / α) * t ^ (-1 / α) * H ^ 2 := by
    rw [mul_pow, mul_pow, mul_pow, root_power_sq hα hA.le, negative_root_power_sq hα ht.le]
    calc
      _ = (Real.exp (-2 * t) * (Real.exp t) ^ 2) *
          ((C / (2 * α)) ^ (1 / α) * t ^ (-1 / α) * H ^ 2) := by ring
      _ = _ := by rw [he, one_mul]
  rw [decay_constant hα hC hH ht, ← hsq] at hdecay
  have hsqle := (mul_le_mul_iff_right₀ (Real.exp_pos (-2 * t))).mp hdecay
  exact (sq_le_sq₀ hz (by positivity)).mp hsqle

end HotSpots.Nash
