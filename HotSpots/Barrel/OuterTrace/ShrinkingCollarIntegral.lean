import HotSpots.Sobolev.Cylinder.L2Sections
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The energy of an integrable function in a shrinking open upper collar
tends to zero. There is no boundary value assumption. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology

namespace HotSpots.L2Sections
variable {β : Type*} [MeasurableSpace β] {μ : Measure ℝ} {ν : Measure β}
  [SFinite μ] [SFinite ν]

theorem shrinking_upper_collar_integral {f : ℝ × β → ℝ}
    (hf : Integrable f (μ.prod ν)) {a : ℕ → ℝ}
    (ha : Tendsto a atTop (𝓝 1)) :
    Tendsto (fun n => ∫ z, f z ∂(μ.restrict (Ioo (a n) 1)).prod ν) atTop (𝓝 0) := by
  classical
  let F (n : ℕ) := (Ioo (a n) 1 ×ˢ (univ : Set β)).indicator f
  have hm (n : ℕ) : AEStronglyMeasurable (F n) (μ.prod ν) :=
    hf.1.indicator (measurableSet_Ioo.prod MeasurableSet.univ)
  have hb (n : ℕ) : ∀ᵐ z ∂μ.prod ν, ‖F n z‖ ≤ ‖f z‖ :=
    Eventually.of_forall fun z => norm_indicator_le_norm_self _ _
  have ht : ∀ᵐ z ∂μ.prod ν, Tendsto (fun n => F n z) atTop (𝓝 (0 : ℝ)) := by
    apply Eventually.of_forall
    intro z
    by_cases hs : z.1 < 1
    · have he : ∀ᶠ n in atTop, z.1 < a n := ha.eventually (Ioi_mem_nhds hs)
      apply tendsto_const_nhds.congr'
      filter_upwards [he] with n hn
      symm
      apply indicator_of_notMem
      exact fun hz => (not_lt_of_ge hn.le) hz.1.1
    · have he : (fun n => F n z) = fun _ => (0 : ℝ) := by
        funext n
        apply indicator_of_notMem
        exact fun hz => hs hz.1.2
      rw [he]
      exact tendsto_const_nhds
  have ht' := tendsto_integral_of_dominated_convergence (μ := μ.prod ν)
    (F := F) (f := fun _ => (0 : ℝ)) (fun z => ‖f z‖) hm hf.norm hb ht
  have he (n : ℕ) : (∫ z, F n z ∂μ.prod ν) =
      ∫ z, f z ∂(μ.restrict (Ioo (a n) 1)).prod ν := by
    rw [Measure.restrict_prod_eq_prod_univ]
    exact integral_indicator (measurableSet_Ioo.prod MeasurableSet.univ)
  simpa only [he, integral_zero] using ht'

end HotSpots.L2Sections

