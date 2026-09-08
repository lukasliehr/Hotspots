import HotSpots.Foundations.CompactParameterIntegral
import HotSpots.Foundations.Basic

/-! Fréchet differentiation of finite-interval integrals on a compact
parameter neighborhood. Continuity supplies all integrability bounds. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology

namespace HotSpots

theorem compactParameterIntegral_hasFDerivAt {n : ℕ} {F : Space n → ℝ → ℝ}
    {F' : Space n → ℝ → Space n →L[ℝ] ℝ} {K : Set (Space n)} {y : Space n}
    (A : ℝ) (hK : IsCompact K) (hy : K ∈ 𝓝 y)
    (hF : ∀ z ∈ K, ContinuousOn (F z) (Icc 0 A))
    (hF' : ContinuousOn (Function.uncurry F') (K ×ˢ Icc 0 A))
    (hd : ∀ z ∈ K, ∀ x ∈ Icc 0 A, HasFDerivAt (fun w => F w x) (F' z x) z) :
    HasFDerivAt (fun z => ∫ x in Ioo 0 A, F z x) (∫ x in Ioo 0 A, F' y x) y := by
  obtain ⟨C, hC⟩ := (hK.prod isCompact_Icc).exists_bound_of_continuousOn hF'
  have hyK : y ∈ K := mem_of_mem_nhds hy
  have hc' : ContinuousOn (F' y) (Icc 0 A) :=
    hF'.comp (continuous_const.prodMk continuous_id).continuousOn (fun x hx => ⟨hyK, hx⟩)
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := volume.restrict (Ioo 0 A))
    (bound := fun _ => C) hy
    (mem_of_superset hy (fun z hz =>
      ((hF z hz).integrableOn_Icc.mono_set Ioo_subset_Icc_self).aestronglyMeasurable))
    ((hF y hyK).integrableOn_Icc.mono_set Ioo_subset_Icc_self)
    (hc'.integrableOn_Icc.mono_set Ioo_subset_Icc_self).aestronglyMeasurable
    ?_ (integrable_const C) ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    intro z hz
    exact hC (z, x) ⟨hz, Ioo_subset_Icc_self hx⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact fun z hz => hd z hz x (Ioo_subset_Icc_self hx)

end HotSpots
