import HotSpots.Sobolev.WeakGradient.SmoothGradient

/-! Products of bounded Lipschitz scalar and vector functions have explicit Lipschitz bounds. -/

noncomputable section
set_option autoImplicit false
open Metric
open scoped NNReal

namespace HotSpots

theorem lipschitz_smul_of_bounded {X E : Type*} [PseudoMetricSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : X → ℝ} {G : X → E}
    {Lf LG Cf CG : ℝ≥0} (hf : LipschitzWith Lf f) (hG : LipschitzWith LG G)
    (hfb : ∀ x, ‖f x‖ ≤ (Cf : ℝ)) (hGb : ∀ x, ‖G x‖ ≤ (CG : ℝ)) :
    LipschitzWith (Cf * LG + CG * Lf) (fun x => f x • G x) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have he : f x • G x - f y • G y = f x • (G x - G y) + (f x - f y) • G y := by
    simp only [smul_sub, sub_smul]
    abel
  rw [dist_eq_norm, he]
  calc
    _ ≤ ‖f x • (G x - G y)‖ + ‖(f x - f y) • G y‖ := norm_add_le _ _
    _ = ‖f x‖ * dist (G x) (G y) + dist (f x) (f y) * ‖G y‖ := by
      rw [norm_smul, norm_smul, dist_eq_norm, dist_eq_norm]
    _ ≤ (Cf : ℝ) * ((LG : ℝ) * dist x y) + ((Lf : ℝ) * dist x y) * (CG : ℝ) :=
      add_le_add (mul_le_mul (hfb x) (hG.dist_le_mul x y) (dist_nonneg) Cf.coe_nonneg)
        (mul_le_mul (hf.dist_le_mul x y) (hGb y) (norm_nonneg _) (by positivity))
    _ = _ := by simp only [NNReal.coe_add, NNReal.coe_mul]; ring

end HotSpots
