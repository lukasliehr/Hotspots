import HotSpots.Sobolev.WeakGradient.LocalMollification
import HotSpots.Sobolev.WeakGradient.WeightedSobolev

/-!
# A zero weak gradient implies an a.e. constant on a connected open set

Mollifications are eventually constant on each interior ball. Their limit
selection is thus locally constant everywhere in the domain, and the a.e.
mollifier convergence theorem identifies it with the original function.
-/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Metric Filter
open scoped Topology ContDiff

namespace HotSpots

variable {d : ℕ} {K : Set (Space d)}

theorem HasH1Gradient.eq_const_of_zero {f : Space d → ℝ}
    (hf : HasH1Gradient K f (fun _ => 0)) (hK : IsOpen K) (hc : IsPreconnected K) :
    ∃ c : ℝ, f =ᵐ[volume.restrict K] (fun _ => c) := by
  let g : Space d → ℝ := fun x => limUnder atTop
    (fun n => Mollification.mollify K ((Mollification.bump d n).normed volume) f x)
  have hlocal : ∀ x ∈ K, g =ᶠ[𝓝 x] (fun _ => g x) := by
    intro x hx
    obtain ⟨R, hR, hb⟩ := Metric.isOpen_iff.mp hK x hx
    have hr : 0 < R / 2 := half_pos hR
    have hb' : ball x (2 * (R / 2)) ⊆ K := by
      rwa [show 2 * (R / 2) = R by ring]
    filter_upwards [ball_mem_nhds x hr] with y hy
    have hsmall : ∀ᶠ n in atTop, (Mollification.bump d n).rOut < R / 2 :=
      (Mollification.bump_rOut_tendsto d).eventually (gt_mem_nhds hr)
    have heq : (fun n => Mollification.mollify K ((Mollification.bump d n).normed volume) f y)
        =ᶠ[atTop] (fun n => Mollification.mollify K ((Mollification.bump d n).normed volume) f x) := by
      filter_upwards [hsmall] with n hn
      exact Mollification.mollify_eq_on_ball hK.measurableSet hf
        (Mollification.bump d n).contDiff_normed
        (Mollification.bump d n).hasCompactSupport_normed hb'
        (by rw [(Mollification.bump d n).tsupport_normed_eq]) hn hy (mem_ball_self hr)
    exact congrArg Filter.lim (Filter.map_congr heq)
  have hderiv : ∀ x ∈ K, HasFDerivAt g (0 : Space d →L[ℝ] ℝ) x := by
    intro x hx
    exact (hasFDerivAt_const (g x) x).congr_of_eventuallyEq (hlocal x hx)
  obtain ⟨c, hgc⟩ := hK.exists_is_const_of_fderiv_eq_zero hc
    (fun x hx => (hderiv x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (hderiv x hx).fderiv)
  refine ⟨c, ?_⟩
  have hae := Mollification.ae_mollify_tendsto hK.measurableSet hf.1
  filter_upwards [ae_restrict_of_ae hae, ae_restrict_mem hK.measurableSet] with x hx hxK
  have hgf : g x = K.indicator f x := hx.limUnder_eq
  rw [indicator_of_mem hxK] at hgf
  exact hgf.symm.trans (hgc x hxK)

namespace WeightedSobolev

theorem energy_eq_zero_iff_constant (w : Weight K) (hK : IsOpen K) (hc : IsPreconnected K)
    [IsFiniteMeasure (volume.restrict K)] (u : graph w) :
    energy w u u = 0 ↔ ∃ c : ℝ, scalarMap w u =ᵐ[w.measure] (fun _ => c) := by
  constructor
  · intro hE
    have hG : gradientMap w u = 0 := inner_self_eq_zero.mp hE
    have hGa : gradientMap w u =ᵐ[w.measure] (fun _ => 0) := by
      rw [hG]
      exact Lp.coeFn_zero (E := Space d) (p := 2) (μ := w.measure)
    have hf := (hasH1Gradient w u).congr Filter.EventuallyEq.rfl (w.ae_iff.mp hGa)
    obtain ⟨c, hc'⟩ := hf.eq_const_of_zero hK hc
    exact ⟨c, w.ae_iff.mpr hc'⟩
  · rintro ⟨c, hc'⟩
    have hbase : scalarMap w u =ᵐ[volume.restrict K] (fun _ => c) := w.ae_iff.mp hc'
    have hconst : HasH1Gradient K (scalarMap w u) (fun _ => 0) :=
      (hasH1Gradient_const K c).congr hbase.symm Filter.EventuallyEq.rfl
    have hGa := (hasH1Gradient w u).unique hconst hK
    have hG : gradientMap w u = 0 := by
      apply Lp.ext
      have hGw : gradientMap w u =ᵐ[w.measure] (fun _ => 0) := w.ae_iff.mpr hGa
      exact hGw.trans (Lp.coeFn_zero (E := Space d) (p := 2) (μ := w.measure)).symm
    rw [energy, hG, inner_zero_left]

end WeightedSobolev
end HotSpots
