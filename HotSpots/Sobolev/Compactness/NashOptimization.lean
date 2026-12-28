import HotSpots.Definitions

/-! Optimization of the actual averaging estimate, including the large-scale case. -/

noncomputable section
set_option autoImplicit false

namespace HotSpots.Nash

theorem optimize_averaging {d A B s X Y E : ℝ}
    (hd : 0 < d) (hB : 0 < B) (hs : 0 < s)
    (hX : 0 < X) (hY : 0 < Y) (hE : 0 ≤ E)
    (hav : ∀ ε : ℝ, 0 < ε → ε ≤ s → X ≤ A * ε ^ 2 * E + B * (ε ^ d)⁻¹ * Y) :
    X ^ (1 + 2 / d) ≤
      (2 * B) ^ (2 / d) * max (2 * A) ((s ^ 2)⁻¹) * (E + X) * Y ^ (2 / d) := by
  let ε : ℝ := (2 * B * Y / X) ^ (1 / d)
  have hq : 0 < 2 * B * Y / X := by positivity
  have hε : 0 < ε := Real.rpow_pos_of_pos hq _
  have hxpow : 0 ≤ X ^ (2 / d) := Real.rpow_nonneg hX.le _
  have hepow : ε ^ d = 2 * B * Y / X := by
    dsimp [ε]
    rw [← Real.rpow_mul hq.le, show (1 / d) * d = 1 by field_simp, Real.rpow_one]
  have he2 : ε ^ 2 = (2 * B * Y / X) ^ (2 / d) := by
    rw [← Real.rpow_natCast ε 2]
    dsimp [ε]
    rw [← Real.rpow_mul hq.le]
    congr 1
    ring
  have hscale : ε ^ 2 * X ^ (2 / d) = (2 * B) ^ (2 / d) * Y ^ (2 / d) := by
    rw [he2, Real.div_rpow (by positivity) hX.le,
      Real.mul_rpow (by positivity : 0 ≤ 2 * B) hY.le]
    exact div_mul_cancel₀ _ (Real.rpow_pos_of_pos hX _).ne'
  have hbalance : B * (ε ^ d)⁻¹ * Y = X / 2 := by
    rw [hepow]
    field_simp
  have hpower : X ^ (1 + 2 / d) = X * X ^ (2 / d) := by
    rw [Real.rpow_add hX, Real.rpow_one]
  by_cases hεs : ε ≤ s
  · have hav' := hav ε hε hεs
    rw [hbalance] at hav'
    have hX' : X ≤ 2 * A * ε ^ 2 * E := by linarith
    have hm := mul_le_mul_of_nonneg_right hX' hxpow
    calc
      X ^ (1 + 2 / d) = X * X ^ (2 / d) := hpower
      _ ≤ 2 * A * E * (ε ^ 2 * X ^ (2 / d)) := by nlinarith only [hm]
      _ = (2 * B) ^ (2 / d) * (2 * A) * E * Y ^ (2 / d) := by rw [hscale]; ring
      _ ≤ _ := by
        gcongr
        · exact le_max_left _ _
        · exact le_add_of_nonneg_right hX.le
  · have hse : s ≤ ε := (lt_of_not_ge hεs).le
    have hsq : s ^ 2 ≤ ε ^ 2 := (sq_le_sq₀ hs.le hε.le).mpr hse
    have hm : s ^ 2 * X ^ (2 / d) ≤ (2 * B) ^ (2 / d) * Y ^ (2 / d) := by
      calc
        _ ≤ ε ^ 2 * X ^ (2 / d) := mul_le_mul_of_nonneg_right hsq hxpow
        _ = _ := hscale
    have hx : X ^ (2 / d) ≤ (s ^ 2)⁻¹ * ((2 * B) ^ (2 / d) * Y ^ (2 / d)) := by
      have h : X ^ (2 / d) ≤ ((2 * B) ^ (2 / d) * Y ^ (2 / d)) / s ^ 2 := by
        apply (le_div_iff₀ (sq_pos_of_pos hs)).mpr
        simpa only [mul_comm] using hm
      simpa only [div_eq_mul_inv, mul_comm] using h
    calc
      X ^ (1 + 2 / d) = X * X ^ (2 / d) := hpower
      _ ≤ X * ((s ^ 2)⁻¹ * ((2 * B) ^ (2 / d) * Y ^ (2 / d))) :=
        mul_le_mul_of_nonneg_left hx hX.le
      _ = (2 * B) ^ (2 / d) * ((s ^ 2)⁻¹) * X * Y ^ (2 / d) := by ring
      _ ≤ _ := by
        gcongr
        · exact le_max_right _ _
        · exact le_add_of_nonneg_left hE

end HotSpots.Nash
