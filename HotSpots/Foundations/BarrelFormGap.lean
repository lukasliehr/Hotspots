import HotSpots.Foundations.BarrelSmoothAngularGap

/-! The angular gap for every actual weighted H1 class, by the already
constructed form projection and compact smooth graph density. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology ENNReal

namespace HotSpots.Barrel

open WeightedSobolev

variable {k p : ℕ} [NeZero p] (hp : 0 < p) {D : Set (Space k)} (W : BaseWeight D)
  (ho : IsOpen D) {R : Space k → ℝ} (hR : ContinuousOn R (closure D))
  (hb : Bornology.IsBounded D) (hc : Convex ℝ (domain p D R)) (hn : (domain p D R).Nonempty)

theorem angularFormProjection_gap_ofHasH1Gradient (hp₂ : 2 ≤ p)
    {f : Space (k + p) → ℝ} {G : Space (k + p) → Space (k + p)}
    (hg : HasH1Gradient (domain p D R) f G) {Rstar : ℝ} (hbound : ∀ x ∈ D, R x ≤ Rstar) :
    ((p : ℝ) - 1) * ‖scalarMap (W.onBarrel p ho hR)
      (ofHasH1Gradient (W.onBarrel p ho hR) hg -
        angularFormProjection hp W ho hR hb hc hn (ofHasH1Gradient (W.onBarrel p ho hR) hg))‖ ^ 2 ≤
    Rstar ^ 2 * ‖gradientMap (W.onBarrel p ho hR)
      (ofHasH1Gradient (W.onBarrel p ho hR) hg -
        angularFormProjection hp W ho hR hb hc hn (ofHasH1Gradient (W.onBarrel p ho hR) hg))‖ ^ 2 := by
  let V := W.onBarrel p ho hR
  let P := angularFormProjection hp W ho hR hb hc hn
  obtain ⟨f, hf, hsm, ht⟩ := exists_smooth_graph_approximation V (domain_open p ho hR)
    (domain_bounded p hb hR) hc hn hg
  have hs : Continuous (fun u : graph V => ((p : ℝ) - 1) * ‖scalarMap V (u - P u)‖ ^ 2) := by fun_prop
  have hv : Continuous (fun u : graph V => Rstar ^ 2 * ‖gradientMap V (u - P u)‖ ^ 2) := by fun_prop
  apply le_of_tendsto_of_tendsto ((hs.tendsto _).comp ht) ((hv.tendsto _).comp ht)
  apply Eventually.of_forall
  intro i
  change ((p : ℝ) - 1) * ‖scalarMap V (ofHasH1Gradient V (hf i) - P (ofHasH1Gradient V (hf i)))‖ ^ 2 ≤ _
  dsimp only [P]
  simp only [map_sub]
  exact smooth_angular_gap hp ho hR W.measurable_ennDensity hp₂ ((hsm i).1.of_le (by simp))
    (scalarMap V (ofHasH1Gradient V (hf i))) (gradientMap V (ofHasH1Gradient V (hf i)))
    (scalar_ofHasH1Gradient V (hf i)) (gradient_ofHasH1Gradient V (hf i)) hbound

theorem angularFormProjection_gap_mul (u : graph (W.onBarrel p ho hR))
    {Rstar : ℝ} (hbound : ∀ x ∈ D, R x ≤ Rstar) :
    ((p : ℝ) - 1) * ‖scalarMap (W.onBarrel p ho hR) (u - angularFormProjection hp W ho hR hb hc hn u)‖ ^ 2 ≤
      Rstar ^ 2 * ‖gradientMap (W.onBarrel p ho hR) (u - angularFormProjection hp W ho hR hb hc hn u)‖ ^ 2 := by
  by_cases hp₂ : 2 ≤ p
  · let V := W.onBarrel p ho hR
    have he : ofHasH1Gradient V (hasH1Gradient V u) = u :=
      scalarMap_injective V (domain_open p ho hR) (Lp.ext (scalar_ofHasH1Gradient V (hasH1Gradient V u)))
    have h := angularFormProjection_gap_ofHasH1Gradient hp W ho hR hb hc hn hp₂ (hasH1Gradient V u) hbound
    rwa [he] at h
  · have hp₁ : p = 1 := by omega
    have he : (p : ℝ) - 1 = 0 := by rw [hp₁]; norm_num
    exact (mul_eq_zero_of_left he _).le.trans (mul_nonneg (sq_nonneg _) (sq_nonneg _))

theorem angularFormProjection_gap (u : graph (W.onBarrel p ho hR))
    {Rstar : ℝ} (hbound : ∀ x ∈ D, R x ≤ Rstar) :
    ((p : ℝ) - 1) / Rstar ^ 2 *
      ‖scalarMap (W.onBarrel p ho hR) (u - angularFormProjection hp W ho hR hb hc hn u)‖ ^ 2 ≤
      energy (W.onBarrel p ho hR) (u - angularFormProjection hp W ho hR hb hc hn u)
        (u - angularFormProjection hp W ho hR hb hc hn u) := by
  obtain ⟨z, hz⟩ := hn
  have hr : 0 < Rstar := lt_of_lt_of_le
    ((norm_nonneg (coordinates k p z).2).trans_lt hz.2) (hbound _ hz.1)
  rw [energy, real_inner_self_eq_norm_sq, div_mul_eq_mul_div]
  apply (div_le_iff₀ (sq_pos_of_pos hr)).mpr
  simpa only [mul_comm] using angularFormProjection_gap_mul hp W ho hR hb hc ⟨z, hz⟩ u hbound

end HotSpots.Barrel
