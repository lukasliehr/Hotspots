import HotSpots.Barrel.OuterTrace.BetaZeroEndpointCollar
import HotSpots.Sobolev.Cylinder.L2Sections

/-! Integrating the zero-endpoint estimate over the genuine unaveraged rays. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace HotSpots.Barrel
variable {β : Type*} [MeasurableSpace β] (ν : Measure β) [SFinite ν]
  {p : ℕ} [NeZero p] (hp : 0 < p)
  {f g : ℝ × β → ℝ}

include hp in
theorem ray_zero_endpoint_collar {a : ℝ} (ha : (1 / 2 : ℝ) ≤ a) (ha1 : a < 1)
    (hf : MemLp f 2 ((beta p).prod ν)) (hg : MemLp g 2 ((beta p).prod ν))
    (hsec : ∀ᵐ y ∂ν, ∃ H : ℝ → ℝ,
      AbsolutelyContinuousOnInterval H a 1 ∧
      H =ᵐ[beta p] (fun s => f (s, y)) ∧
      deriv H =ᵐ[volume.restrict (Ioo a 1)] (fun s => g (s, y)) ∧ H 1 = 0) :
    (∫ z, ‖f z‖ ^ 2 ∂((beta p).restrict (Ioo a 1)).prod ν) ≤
      betaCollarFactor p * (1 - a) ^ 2 *
        ∫ z, ‖g z‖ ^ 2 ∂((beta p).restrict (Ioo a 1)).prod ν := by
  have hf' := hf.mono_measure
    (Measure.prod_mono (Measure.restrict_le_self : (beta p).restrict (Ioo a 1) ≤ beta p) le_rfl)
  have hg' := hg.mono_measure
    (Measure.prod_mono (Measure.restrict_le_self : (beta p).restrict (Ioo a 1) ≤ beta p) le_rfl)
  have hi := integral_mono_ae (L2Sections.integral_sq_left_integrable hf')
    ((L2Sections.integral_sq_left_integrable hg').const_mul
      (betaCollarFactor p * (1 - a) ^ 2)) ?_
  · rw [integral_const_mul, L2Sections.integral_sq_left_eq hf',
      L2Sections.integral_sq_left_eq hg'] at hi
    exact hi
  · filter_upwards [hsec, L2Sections.memLp_left_ae hg'] with y hy hgy
    obtain ⟨H, hac, he, hd, hz⟩ := hy
    have hcol := beta_zero_right_collar hp ha ha1.le hac hgy hd hz
    have heq : (∫ s in Ioo a 1, ‖H s‖ ^ 2 ∂beta p) =
        ∫ s in Ioo a 1, ‖f (s, y)‖ ^ 2 ∂beta p :=
      integral_congr_ae ((ae_restrict_of_ae he).mono
        fun s hs => congrArg (fun t : ℝ => ‖t‖ ^ 2) hs)
    exact heq.symm.trans_le hcol

end HotSpots.Barrel
