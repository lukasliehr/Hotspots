import HotSpots.Core.Potential.BoundedLipschitzProduct
import Mathlib.Analysis.Normed.Field.Basic

/-! Explicit Lipschitz bounds for reciprocals bounded away from zero,
and bounded products on a restricted domain. -/
noncomputable section
set_option autoImplicit false
open Set Metric
open scoped NNReal

namespace HotSpots

theorem lipschitzOn_smul_of_bounded {X E : Type*} [PseudoMetricSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set X}
    {f : X → ℝ} {G : X → E} {Lf LG Cf CG : ℝ≥0}
    (hf : LipschitzOnWith Lf f s) (hG : LipschitzOnWith LG G s)
    (hfb : ∀ x ∈ s, ‖f x‖ ≤ (Cf : ℝ)) (hGb : ∀ x ∈ s, ‖G x‖ ≤ (CG : ℝ)) :
    LipschitzOnWith (Cf * LG + CG * Lf) (fun x => f x • G x) s := by
  have hf' : LipschitzWith Lf (fun x : s => f x) :=
    LipschitzWith.of_dist_le_mul fun x y => hf.dist_le_mul x x.property y y.property
  have hG' : LipschitzWith LG (fun x : s => G x) :=
    LipschitzWith.of_dist_le_mul fun x y => hG.dist_le_mul x x.property y y.property
  have hp := lipschitz_smul_of_bounded hf' hG'
    (fun x => hfb x x.property) (fun x => hGb x x.property)
  exact LipschitzOnWith.of_dist_le_mul fun x hx y hy =>
    hp.dist_le_mul ⟨x, hx⟩ ⟨y, hy⟩

theorem lipschitzOn_inv_of_positive_lower {X : Type*} [PseudoMetricSpace X]
    {s : Set X} {f : X → ℝ} {L m : ℝ≥0} (hm : 0 < m)
    (hf : LipschitzOnWith L f s) (hlower : ∀ x ∈ s, (m : ℝ) ≤ f x) :
    LipschitzOnWith (L / m ^ 2) (fun x => (f x)⁻¹) s := by
  have hmr : 0 < (m : ℝ) := by exact_mod_cast hm
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  have hxpos : 0 < f x := hmr.trans_le (hlower x hx)
  have hypos : 0 < f y := hmr.trans_le (hlower y hy)
  have hprod : (m : ℝ) ^ 2 ≤ f x * f y := by
    have h := mul_le_mul (hlower x hx) (hlower y hy) hmr.le hxpos.le
    simpa only [pow_two] using h
  calc
    dist (f x)⁻¹ (f y)⁻¹ = dist (f x) (f y) / (f x * f y) := by
      rw [dist_inv_inv₀ hxpos.ne' hypos.ne',
        Real.norm_of_nonneg hxpos.le, Real.norm_of_nonneg hypos.le]
    _ ≤ dist (f x) (f y) / (m : ℝ) ^ 2 :=
      div_le_div_of_nonneg_left dist_nonneg (sq_pos_of_pos hmr) hprod
    _ ≤ ((L : ℝ) * dist x y) / (m : ℝ) ^ 2 :=
      (div_le_div_iff_of_pos_right (sq_pos_of_pos hmr)).mpr (hf.dist_le_mul x hx y hy)
    _ = _ := by simp only [NNReal.coe_div, NNReal.coe_pow]; ring

end HotSpots
