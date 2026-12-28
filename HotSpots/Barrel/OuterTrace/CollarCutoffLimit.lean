import HotSpots.Barrel.OuterTrace.CollarCutoff
import HotSpots.Sobolev.Calculus.LevelSetRegularization
import HotSpots.Sobolev.Calculus.L2DominatedLimit

/-! A concrete sequence of shrinking collar widths and the scalar/vector
L2 convergence of the corresponding bounded cutoff multipliers. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology NNReal

namespace HotSpots.CollarCutoff

def width (n : ℕ) : ℝ≥0 := ⟨LevelSet.scale n / 8, by
  exact div_nonneg (LevelSet.scale_pos n).le (by norm_num)⟩

theorem width_pos (n : ℕ) : 0 < width n := by
  change 0 < LevelSet.scale n / 8
  exact div_pos (LevelSet.scale_pos n) (by norm_num)

theorem width_lt_quarter (n : ℕ) : (width n : ℝ) < 1 / 4 := by
  change LevelSet.scale n / 8 < 1 / 4
  have h := LevelSet.scale_le_one n
  linarith

theorem width_tendsto : Tendsto (fun n => (width n : ℝ)) atTop (𝓝 0) := by
  change Tendsto (fun n => LevelSet.scale n / 8) atTop (𝓝 0)
  simpa only [zero_div] using LevelSet.scale_tendsto.div_const 8

theorem value_tendsto_one {s : ℝ} (hs : s < 1) :
    Tendsto (fun n => value (width n) s) atTop (𝓝 1) := by
  have hpos : 0 < (1 - s) / 2 := by linarith
  apply tendsto_const_nhds.congr'
  filter_upwards [width_tendsto.eventually (gt_mem_nhds hpos)] with n hn
  exact (eq_one (width_pos n) (by linarith)).symm

theorem smul_error_tendsto {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {rho : α → ℝ} {f : α → E}
    (hrho : ∀ᵐ x ∂μ, rho x < 1)
    (hm : ∀ n, AEStronglyMeasurable (fun x => value (width n) (rho x)) μ)
    (hf : MemLp f 2 μ) :
    Tendsto (fun n => ∫ x, ‖value (width n) (rho x) • f x - f x‖ ^ 2 ∂μ)
      atTop (𝓝 0) := by
  apply (L2Composition.dominated_limit (fun n => (hm n).smul hf.1) hf.norm ?_ ?_).2
  · intro n
    apply Eventually.of_forall
    intro x
    change ‖value (width n) (rho x) • f x‖ ≤ ‖‖f x‖‖
    rw [norm_smul, norm_norm, Real.norm_eq_abs,
      abs_of_nonneg (bounds (width n) (rho x)).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (bounds (width n) (rho x)).2
  · filter_upwards [hrho] with x hx
    simpa only [one_smul, Pi.smul_apply] using!
      (value_tendsto_one hx).smul (tendsto_const_nhds (x := f x))

end HotSpots.CollarCutoff
