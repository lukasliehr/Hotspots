import HotSpots.Barrel.RadialSpectrum.FiberwiseScaling

/-! Local Lipschitz control of variable radial scaling on the closed unit
radial interval, using only the actual base Lipschitz and radius bounds. -/

noncomputable section
set_option autoImplicit false
open Set
open scoped NNReal

namespace HotSpots.MeasureTransport

theorem fiberScale_lipschitzOn {k : ℕ} {D : Set (Space k)} {R : Space k → ℝ}
    {L C : ℝ≥0} (hR : LipschitzOnWith L R D) (hb : ∀ x ∈ D, ‖R x‖ ≤ (C : ℝ)) :
    LipschitzOnWith (1 + C + L) (fiberScale R) (D ×ˢ Icc (0 : ℝ) 1) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  have hd₁ : dist x.1 y.1 ≤ dist x y := le_max_left _ _
  have hd₂ : dist x.2 y.2 ≤ dist x y := le_max_right _ _
  have hyr : ‖y.2‖ ≤ 1 := by rw [Real.norm_eq_abs, abs_of_nonneg hy.2.1]; exact hy.2.2
  have hs : R x.1 * x.2 - R y.1 * y.2 = R x.1 * (x.2 - y.2) + (R x.1 - R y.1) * y.2 := by ring
  have hr : dist (R x.1 * x.2) (R y.1 * y.2) ≤ ((C : ℝ) + L) * dist x y := by
    rw [dist_eq_norm, hs]
    calc
      _ ≤ ‖R x.1 * (x.2 - y.2)‖ + ‖(R x.1 - R y.1) * y.2‖ := norm_add_le _ _
      _ = ‖R x.1‖ * dist x.2 y.2 + dist (R x.1) (R y.1) * ‖y.2‖ := by
        simp only [norm_mul, dist_eq_norm]
      _ ≤ (C : ℝ) * dist x y + ((L : ℝ) * dist x y) * 1 := by
        apply add_le_add
        · exact mul_le_mul (hb x.1 hx.1) hd₂ dist_nonneg C.coe_nonneg
        · exact mul_le_mul ((hR.dist_le_mul x.1 hx.1 y.1 hy.1).trans
            (mul_le_mul_of_nonneg_left hd₁ L.coe_nonneg)) hyr (norm_nonneg _)
              (mul_nonneg L.coe_nonneg dist_nonneg)
      _ = _ := by ring
  change max (dist x.1 y.1) (dist (R x.1 * x.2) (R y.1 * y.2)) ≤ _
  simp only [NNReal.coe_add, NNReal.coe_one]
  apply max_le
  · nlinarith [mul_nonneg (add_nonneg C.coe_nonneg L.coe_nonneg) (dist_nonneg (x := x) (y := y))]
  · nlinarith [dist_nonneg (x := x) (y := y)]

end HotSpots.MeasureTransport
