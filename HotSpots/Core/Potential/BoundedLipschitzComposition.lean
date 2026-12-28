import HotSpots.Core.Potential.SecondComposition

/-! Composition of bounded families of linear maps preserves Lipschitz bounds on a set. -/

noncomputable section
set_option autoImplicit false
open Set Metric
open scoped NNReal

namespace HotSpots

theorem lipschitzOn_clm_comp_of_bounded {X E F G : Type*} [PseudoMetricSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {s : Set X}
    {A : X → F →L[ℝ] G} {B : X → E →L[ℝ] F} {LA LB CA CB : ℝ≥0}
    (hA : LipschitzOnWith LA A s) (hB : LipschitzOnWith LB B s)
    (hAb : ∀ x ∈ s, ‖A x‖ ≤ (CA : ℝ)) (hBb : ∀ x ∈ s, ‖B x‖ ≤ (CB : ℝ)) :
    LipschitzOnWith (CA * LB + CB * LA) (fun x => (A x).comp (B x)) s := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  have he : (A x).comp (B x) - (A y).comp (B y) =
      (A x).comp (B x - B y) + (A x - A y).comp (B y) := by
    ext v
    simp only [ContinuousLinearMap.comp_apply, sub_apply, add_apply, map_sub]
    abel
  have hAd : ‖A x - A y‖ ≤ (LA : ℝ) * dist x y := by
    simpa only [dist_eq_norm] using hA.dist_le_mul x hx y hy
  have hBd : ‖B x - B y‖ ≤ (LB : ℝ) * dist x y := by
    simpa only [dist_eq_norm] using hB.dist_le_mul x hx y hy
  rw [dist_eq_norm, he]
  calc
    _ ≤ ‖(A x).comp (B x - B y)‖ + ‖(A x - A y).comp (B y)‖ :=
      norm_add_le ((A x).comp (B x - B y)) ((A x - A y).comp (B y))
    _ ≤ ‖A x‖ * ‖B x - B y‖ + ‖A x - A y‖ * ‖B y‖ :=
      add_le_add (ContinuousLinearMap.opNorm_comp_le _ _) (ContinuousLinearMap.opNorm_comp_le _ _)
    _ ≤ (CA : ℝ) * ((LB : ℝ) * dist x y) + ((LA : ℝ) * dist x y) * (CB : ℝ) :=
      add_le_add (mul_le_mul (hAb x hx) hBd (norm_nonneg _) CA.coe_nonneg)
        (mul_le_mul hAd (hBb y hy) (norm_nonneg _) (by positivity))
    _ = _ := by simp only [NNReal.coe_add, NNReal.coe_mul]; ring

end HotSpots
