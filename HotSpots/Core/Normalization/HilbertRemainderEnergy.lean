import HotSpots.Core.Normalization.FormEigenRemainder

/-! A quadratic identity in two Hilbert spaces, for later concrete energy applications. -/
noncomputable section
set_option autoImplicit false
namespace HotSpots
theorem hilbert_remainder_energy {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] (x y : H) (X Y : G) (c ev : ℝ)
    (hYY : inner ℝ Y Y = ev * inner ℝ y y) (hYX : inner ℝ Y X = ev * inner ℝ y x) :
    inner ℝ (X - c • Y) (X - c • Y) = inner ℝ X X - ev * ‖x‖ ^ 2 + ev * ‖x - c • y‖ ^ 2 := by
  have hXY : inner ℝ X Y = ev * inner ℝ x y := by
    exact (show inner ℝ X Y = inner ℝ Y X from real_inner_comm _ _).trans
      (hYX.trans (congrArg (fun r : ℝ => ev * r) (real_inner_comm _ _)))
  rw [← real_inner_self_eq_norm_sq x, ← real_inner_self_eq_norm_sq (x - c • y)]
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    hYY, hYX, hXY, ← real_inner_comm y x]
  ring
end HotSpots
