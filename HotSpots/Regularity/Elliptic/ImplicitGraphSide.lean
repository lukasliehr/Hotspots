import HotSpots.Regularity.Elliptic.SmoothLocalInverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! A negative normal derivative identifies the sublevel side of the
implicit graph, by the one-dimensional mean value theorem on each slice. -/
noncomputable section
set_option autoImplicit false
open Set Filter
open scoped Topology ContDiff

namespace HotSpots
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem implicit_graph_side {F : E × ℝ → ℝ} (hF : ContDiff ℝ ∞ F)
    (hn : (fderiv ℝ F 0) (0, 1) < 0) {ψ : E → ℝ}
    (hψ : ContinuousAt ψ 0) (hψ0 : ψ 0 = 0)
    (hlevel : ∀ᶠ y in 𝓝 (0 : E), F (y, ψ y) = F 0) :
    ∀ᶠ p : E × ℝ in 𝓝 0, F p < F 0 ↔ ψ p.1 < p.2 := by
  have hc : Continuous (fun p => (fderiv ℝ F p) (0, 1)) :=
    (hF.continuous_fderiv (by simp)).clm_apply continuous_const
  have hneg : {p : E × ℝ | (fderiv ℝ F p) (0, 1) < 0} ∈ 𝓝 0 :=
    hc.continuousAt.preimage_mem_nhds (gt_mem_nhds hn)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hneg
  have hnorm : ∀ᶠ p : E × ℝ in 𝓝 0, ‖p‖ < ε := by
    simpa only [Metric.ball, dist_zero_right] using! Metric.ball_mem_nhds (0 : E × ℝ) hε
  have htψ : Tendsto (fun p : E × ℝ => ψ p.1) (𝓝 0) (𝓝 0) := by
    simpa only [Prod.fst_zero, hψ0] using! hψ.tendsto.comp (continuous_fst.tendsto (0 : E × ℝ))
  have hψI : ∀ᶠ p : E × ℝ in 𝓝 0, ψ p.1 ∈ Ioo (-ε) ε :=
    htψ.eventually (Ioo_mem_nhds (by linarith) hε)
  have hroot : ∀ᶠ p : E × ℝ in 𝓝 0, F (p.1, ψ p.1) = F 0 :=
    (continuous_fst.tendsto (0 : E × ℝ)).eventually hlevel
  filter_upwards [hnorm, hψI, hroot] with p hp hψp hrootp
  change max ‖p.1‖ ‖p.2‖ < ε at hp
  have hp₁ := (max_lt_iff.mp hp).1
  have hp₂ : p.2 ∈ Ioo (-ε) ε := by
    exact abs_lt.mp (by simpa only [Real.norm_eq_abs] using (max_lt_iff.mp hp).2)
  have hanti : StrictAntiOn (fun t : ℝ => F (p.1, t)) (Ioo (-ε) ε) := by
    apply strictAntiOn_of_deriv_neg (convex_Ioo _ _)
      (hF.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
    intro t ht
    have htI : t ∈ Ioo (-ε) ε := interior_subset ht
    have hd : HasDerivAt (fun t : ℝ => F (p.1, t)) ((fderiv ℝ F (p.1, t)) (0, 1)) t :=
      (((hF.differentiable (by simp)) (p.1, t)).hasFDerivAt).comp_hasDerivAt t
        ((hasDerivAt_const t p.1).prodMk (hasDerivAt_id t))
    change deriv (fun t : ℝ => F (p.1, t)) t < 0
    rw [hd.deriv]
    apply hball
    change dist (p.1, t) 0 < ε
    rw [dist_zero_right, Prod.norm_def, max_lt_iff]
    exact ⟨hp₁, by simpa only [Real.norm_eq_abs] using abs_lt.mpr htI⟩
  rw [← hrootp]
  exact hanti.lt_iff_gt hp₂ hψp

end HotSpots
