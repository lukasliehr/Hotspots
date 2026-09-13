import HotSpots.Foundations.WingHeatGeometry

/-! The fixed clipping parameter determines the positive wing drift. -/
noncomputable section
set_option autoImplicit false
open Set
namespace HotSpots.Wing

theorem exists_clipping_drift {astar : ℝ} (hstar : astar ∈ Ioo (0 : ℝ) (3 / 4)) :
    ∃ c : ℝ, 0 < c ∧ Real.exp (-2 * c) = astar := by
  have hlog : Real.log astar < 0 := Real.log_neg hstar.1 (hstar.2.trans (by norm_num))
  refine ⟨-Real.log astar / 2, by linarith, ?_⟩
  rw [show -2 * (-Real.log astar / 2) = Real.log astar by ring, Real.exp_log hstar.1]

end HotSpots.Wing
