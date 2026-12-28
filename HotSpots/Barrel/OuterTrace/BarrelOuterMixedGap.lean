import HotSpots.Barrel.OuterTrace.BarrelOuterMixedSpace

/-! The anchored ray inequality integrated on the actual zero-trace graph. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace HotSpots.Barrel
open WeightedSobolev

theorem integral_sq_le_of_rayEndpoint_zero {β : Type*} [MeasurableSpace β]
    (ν : Measure β) [SFinite ν] {p : ℕ} [NeZero p] (hp : 0 < p)
    {f g : ℝ × β → ℝ}
    (hf : MemLp f 2 ((beta p).prod ν)) (hg : MemLp g 2 ((beta p).prod ν))
    (hsec : ∀ᵐ y ∂ν, ∃ H : ℝ → ℝ,
      (∀ a ∈ Ioo (0 : ℝ) 1, AbsolutelyContinuousOnInterval H a 1) ∧
      H =ᵐ[beta p] (fun s => f (s, y)) ∧
      (∀ a ∈ Ioo (0 : ℝ) 1,
        deriv H =ᵐ[volume.restrict (Ioo a 1)] (fun s => g (s, y))) ∧
      MemLp H 2 (beta p) ∧ MemLp (fun s => g (s, y)) 2 (beta p))
    (hz : rayEndpoint f g =ᵐ[ν] (fun _ => 0)) :
    (∫ z, ‖f z‖ ^ 2 ∂(beta p).prod ν) ≤
      (4 / (p : ℝ) ^ 2) * ∫ z, ‖g z‖ ^ 2 ∂(beta p).prod ν := by
  have hs : ∀ᵐ y ∂ν, (∫ s, ‖f (s, y)‖ ^ 2 ∂beta p) ≤
      (4 / (p : ℝ) ^ 2) * ∫ s, ‖g (s, y)‖ ^ 2 ∂beta p := by
    filter_upwards [hsec, hz] with y hy hy0
    obtain ⟨H, hac, he, hd, hH, hgy⟩ := hy
    have hH0 : H 1 = 0 := (rayEndpoint_eq hp hac he hd).symm.trans hy0
    have hb := (radial_anchored_trace_bound hp hac hd hH (beta_radius_mul_memLp hp hgy)).1
    simp only [hH0, sub_zero] at hb
    have hi : (∫ s, H s ^ 2 ∂beta p) = ∫ s, f (s, y) ^ 2 ∂beta p :=
      integral_congr_ae (he.mono fun s hs => congrArg (fun t : ℝ => t ^ 2) hs)
    rw [hi] at hb
    have hb' := hb.trans (mul_le_mul_of_nonneg_left (beta_radius_energy_le hp hgy) (by positivity))
    simpa only [Real.norm_eq_abs, sq_abs] using hb'
  have hi := integral_mono_ae (L2Sections.integral_sq_left_integrable hf)
    ((L2Sections.integral_sq_left_integrable hg).const_mul (4 / (p : ℝ) ^ 2)) hs
  rw [integral_const_mul, L2Sections.integral_sq_left_eq hf,
    L2Sections.integral_sq_left_eq hg] at hi
  exact hi

variable {k p : ℕ} [NeZero p] (hp : 0 < p) {D : Set (Space k)} (W : BaseWeight D)
  (ho : IsOpen D) {R : Space k → ℝ} (hR : ContinuousOn R (closure D))
  (hD : IsBoundedConvexDomain D) (hconc : ConcaveOn ℝ (closure D) R)
  (hpositive : ∀ x ∈ closure D, 0 < R x)
  [IsProbabilityMeasure (weightedVolume p D R W.ennDensity)]
  {C : ℝ≥0} (hbound : ∀ x ∈ D, R x ≤ C)

local notation "V" => W.onBarrel p ho hR
local notation "Tr" => outerTrace hp W ho hR hD hconc hpositive hbound
local notation "S" => outerMixedSpace hp W ho hR hD hconc hpositive hbound

theorem outerMixed_fiber_bound (u : S) :
    ‖scalarMap V u.val‖ ^ 2 ≤ (4 * (C : ℝ) ^ 2 / (p : ℝ) ^ 2) *
      ‖fiberL2 (weightedVolume p D R W.ennDensity) k p (gradientMap V u.val)‖ ^ 2 := by
  let hpos : ∀ x ∈ D, 0 < R x := fun x hx => hpositive x (subset_closure hx)
  let hd := barrel_smoothGraphDensity (p := p) W ho hR hD hconc hpositive
  let F := graphRayMap hp W ho hR hpos
  let B := graphRayDerivativeMap hp W ho hR hpos hbound
  have hz : rayEndpoint (F u.val) (B u.val) =ᵐ[rayParameterMeasure p D R W.ennDensity]
      (fun _ => 0) := by
    have ht := graphRayTrace_ae hp W ho hR hpos hbound hd u.val
    change Tr u.val =ᵐ[rayParameterMeasure p D R W.ennDensity]
      rayEndpoint (F u.val) (B u.val) at ht
    rw [(mem_outerMixedSpace hp W ho hR hD hconc hpositive hbound u.val).mp u.property] at ht
    exact ht.symm.trans (Lp.coeFn_zero _ _ _)
  have hi := integral_sq_le_of_rayEndpoint_zero (rayParameterMeasure p D R W.ennDensity) hp
    (Lp.memLp (F u.val)) (Lp.memLp (B u.val))
    (graphRay_local_ac hp W ho hR hpos hbound hd u.val) hz
  have hin : ‖F u.val‖ ^ 2 ≤ (4 / (p : ℝ) ^ 2) * ‖B u.val‖ ^ 2 :=
    (BoundedWeight.l2_norm_sq_integral (F u.val)).trans_le
      (hi.trans_eq (congrArg (fun t : ℝ => (4 / (p : ℝ) ^ 2) * t)
        (BoundedWeight.l2_norm_sq_integral (B u.val)).symm))
  have hF : ‖F u.val‖ = ‖scalarMap V u.val‖ :=
    rayPullback_norm hp ho hR hpos W.measurable_ennDensity ℝ _
  have hiNorm := (congrArg (fun t : ℝ => t ^ 2) hF.symm).trans_le hin
  have hB := rayDerivativeMap_norm_le hp ho hR hpos W.measurable_ennDensity hbound
    (gradientMap V u.val)
  have hs := pow_le_pow_left₀ (norm_nonneg _) hB 2
  have hh := hiNorm.trans (mul_le_mul_of_nonneg_left hs (by positivity))
  rw [mul_pow] at hh
  have halg : (4 / (p : ℝ) ^ 2) * ((C : ℝ) ^ 2 *
      ‖fiberL2 (weightedVolume p D R W.ennDensity) k p (gradientMap V u.val)‖ ^ 2) =
      (4 * (C : ℝ) ^ 2 / (p : ℝ) ^ 2) *
      ‖fiberL2 (weightedVolume p D R W.ennDensity) k p (gradientMap V u.val)‖ ^ 2 := by ring
  rw [halg] at hh
  exact hh

theorem outerMixed_energy_bound (u : S) :
    ‖scalarMap V u.val‖ ^ 2 ≤ (4 * (C : ℝ) ^ 2 / (p : ℝ) ^ 2) *
      energy V u.val u.val := by
  have hf := pow_le_pow_left₀ (norm_nonneg _)
    (fiberL2_norm_le (weightedVolume p D R W.ennDensity) k p (gradientMap V u.val)) 2
  have hi := (outerMixed_fiber_bound hp W ho hR hD hconc hpositive hbound u).trans
    (mul_le_mul_of_nonneg_left hf (by positivity))
  simpa only [energy, real_inner_self_eq_norm_sq] using! hi

theorem outerMixed_gap (u : S) :
    ((p : ℝ) ^ 2 / (4 * (C : ℝ) ^ 2)) * ‖scalarMap V u.val‖ ^ 2 ≤
      energy V u.val u.val := by
  obtain ⟨x, hx⟩ := hD.1
  have hC : 0 < (C : ℝ) := (hpositive x (subset_closure hx)).trans_le (hbound x hx)
  have hpp : 0 < (p : ℝ) ^ 2 := sq_pos_of_pos (by exact_mod_cast hp)
  have hcc : 0 < 4 * (C : ℝ) ^ 2 := by positivity
  have hi := outerMixed_energy_bound hp W ho hR hD hconc hpositive hbound u
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ hcc).mpr
  have hi' := (le_div_iff₀ hpp).mp
    (show ‖scalarMap V u.val‖ ^ 2 ≤ (4 * (C : ℝ) ^ 2 * energy V u.val u.val) / (p : ℝ) ^ 2 by
      simpa only [div_mul_eq_mul_div] using hi)
  nlinarith

theorem outerMixed_paper_gap {T : ℝ} (hT : 0 < T)
    (hCT : (C : ℝ) ^ 2 ≤ 2 * T * p) (u : S) :
    ((p : ℝ) / (8 * T)) * ‖scalarMap V u.val‖ ^ 2 ≤ energy V u.val u.val := by
  have hpr : 0 < (p : ℝ) := by exact_mod_cast hp
  have hi := outerMixed_energy_bound hp W ho hR hD hconc hpositive hbound u
  have hc : 4 * (C : ℝ) ^ 2 / (p : ℝ) ^ 2 ≤ 8 * T / p := by
    apply (div_le_div_iff₀ (sq_pos_of_pos hpr) hpr).mpr
    nlinarith
  have hi' := hi.trans (mul_le_mul_of_nonneg_right hc (energy_nonneg V u.val))
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ (by positivity : 0 < 8 * T)).mpr
  have hi'' := (le_div_iff₀ hpr).mp
    (show ‖scalarMap V u.val‖ ^ 2 ≤ (8 * T * energy V u.val u.val) / p by
      simpa only [div_mul_eq_mul_div] using hi')
  nlinarith

end HotSpots.Barrel
