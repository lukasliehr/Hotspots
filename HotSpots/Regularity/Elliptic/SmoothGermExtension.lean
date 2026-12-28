import HotSpots.Regularity.DifferenceQuotients.LocalSmoothCoefficient
import HotSpots.Regularity.Elliptic.SmallCoordinateBox

/-! A smooth function on an open neighborhood of the origin has a globally
smooth representative agreeing throughout a smaller neighborhood. -/
noncomputable section
set_option autoImplicit false
open Set Filter
open scoped Topology ContDiff

namespace HotSpots.Mollification
variable {d : ℕ}

theorem exists_smooth_germ_extension {f : Space d → ℝ} {O : Set (Space d)}
    (ho : IsOpen O) (h0 : (0 : Space d) ∈ O) (hf : ContDiffOn ℝ ∞ f O) :
    ∃ g : Space d → ℝ, ContDiff ℝ ∞ g ∧ g =ᶠ[𝓝 0] f := by
  let V := O ∩ Metric.ball 0 1
  have hv : IsOpen V := ho.inter Metric.isOpen_ball
  have h0v : (0 : Space d) ∈ V := ⟨h0, by simp⟩
  have hb : Bornology.IsBounded V := Metric.isBounded_ball.subset inter_subset_right
  obtain ⟨r, hr, hrv⟩ := Rectangles.exists_closed_fullBox_subset (hv.mem_nhds h0v)
  obtain ⟨g, hg, _, he⟩ := exists_smooth_extension hv hb
    (Rectangles.box_bounded _ _).isCompact_closure hrv (hf.mono inter_subset_left)
  refine ⟨g, hg, ?_⟩
  filter_upwards [(Rectangles.box_open _ _).mem_nhds (Rectangles.zero_mem_fullBox hr)] with x hx
  exact he x (subset_closure hx)

end HotSpots.Mollification
