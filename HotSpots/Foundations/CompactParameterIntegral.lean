import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Normed.Group.Bounded

/-! Differentiation on a finite integration interval. Joint continuity on
the compact parameter rectangle supplies an actual integrable dominator. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology

namespace HotSpots

theorem compactParameterIntegral_hasDerivAt {F F' : ℝ → ℝ → ℝ}
    (hF : Continuous (Function.uncurry F))
    (hF' : Continuous (Function.uncurry F'))
    (hd : ∀ a x, HasDerivAt (fun b => F b x) (F' a x) a) (A a : ℝ) :
    HasDerivAt (fun b => ∫ x in Ioo 0 A, F b x) (∫ x in Ioo 0 A, F' a x) a := by
  have hc : IsCompact (Icc (a - 1) (a + 1) ×ˢ Icc (0 : ℝ) A) :=
    isCompact_Icc.prod isCompact_Icc
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn hF'.continuousOn
  have hs : Icc (a - 1) (a + 1) ∈ 𝓝 a := Icc_mem_nhds (by linarith) (by linarith)
  have hcont : ∀ b, Continuous (F b) := fun b =>
    hF.comp (continuous_const.prodMk continuous_id)
  have hcont' : Continuous (F' a) :=
    hF'.comp (continuous_const.prodMk continuous_id)
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioo 0 A))
    (bound := fun _ => C) hs
    (Eventually.of_forall (fun b => (hcont b).aestronglyMeasurable))
    ((hcont a).integrableOn_Icc.mono_set Ioo_subset_Icc_self)
    hcont'.aestronglyMeasurable ?_ (integrable_const C) ?_).2
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    intro b hb
    exact hC (b, x) ⟨hb, Ioo_subset_Icc_self hx⟩
  · exact Eventually.of_forall (fun x b _ => hd b x)

end HotSpots
