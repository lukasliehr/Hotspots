import HotSpots.Sobolev.WeakGradient.WeightedMeasure
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! A pointwise limit of representatives of an L2-convergent sequence is the
actual L2 limit almost everywhere, by a single subsequence in measure. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology

namespace HotSpots
variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

theorem l2_pointwise_limit_ae {u : ℕ → Lp ℝ 2 μ} {v : Lp ℝ 2 μ} {f : ℕ → α → ℝ} {F : α → ℝ}
    (hu : Tendsto u atTop (𝓝 v)) (he : ∀ j, u j =ᵐ[μ] f j)
    (hF : ∀ x, Tendsto (fun j => f j x) atTop (𝓝 (F x))) : F =ᵐ[μ] v := by
  obtain ⟨σ, hσ, ha⟩ := (tendstoInMeasure_of_tendsto_Lp hu).exists_seq_tendsto_ae
  filter_upwards [ha, ae_all_iff.mpr he] with x hx hall
  have ht := (hF x).comp hσ.tendsto_atTop
  have heq : (fun j => f (σ j) x) = (fun j => u (σ j) x) := funext fun j => (hall (σ j)).symm
  simp only [Function.comp_def] at ht
  rw [heq] at ht
  exact tendsto_nhds_unique ht hx

end HotSpots
