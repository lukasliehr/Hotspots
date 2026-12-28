import HotSpots.Regularity.DifferenceQuotients.LocalSmoothCoefficient

/-! A potential smooth near the closed domain has a global smooth extension
with the same values on the closure and the same gradient in the domain. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology ContDiff

namespace HotSpots
variable {d : ℕ} {D O : Set (Space d)} {U : Space d → ℝ}

theorem local_potential_extension (hD : IsOpen D) (hb : Bornology.IsBounded D)
    (hO : IsOpen O) (hDO : closure D ⊆ O) (hU : ContDiffOn ℝ ∞ U O) :
    ∃ V : Space d → ℝ, ContDiff ℝ ∞ V ∧ EqOn V U (closure D) ∧
      EqOn (gradient V) (gradient U) D := by
  have hK := hb.isCompact_closure
  obtain ⟨R, hR⟩ := hK.isBounded.subset_ball (0 : Space d)
  let A := O ∩ Metric.ball 0 R
  have hA : IsOpen A := hO.inter Metric.isOpen_ball
  have hbA : Bornology.IsBounded A := Metric.isBounded_ball.subset inter_subset_right
  have hKA : closure D ⊆ A := fun x hx => ⟨hDO hx, hR hx⟩
  obtain ⟨V, hV, _, he⟩ := Mollification.exists_smooth_extension hA hbA hK hKA
    (hU.mono inter_subset_left)
  refine ⟨V, hV, he, ?_⟩
  intro x hx
  have hev : V =ᶠ[𝓝 x] U := (hD.eventually_mem hx).mono fun y hy => he y (subset_closure hy)
  apply ext_inner_right ℝ
  intro z
  rw [inner_gradient_left, inner_gradient_left, hev.fderiv_eq]

end HotSpots
