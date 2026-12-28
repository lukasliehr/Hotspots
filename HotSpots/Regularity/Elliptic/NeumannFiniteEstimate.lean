import HotSpots.Regularity.Elliptic.AtlasNeumannRegularity
import HotSpots.Regularity.Elliptic.NeumannEquationSpace
import HotSpots.Regularity.Elliptic.WeakArrayClosedGraphLift

/-! The global finite-order norm estimate on the original H1/Hm data follows
from actual global membership and the closed graph theorem. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 100000
open MeasureTheory Set Filter
open scoped ContDiff

namespace HotSpots
open WeakArray
variable {n m : ℕ} {ι : Type*} [Fintype ι] {D : Set (Space (n + 1))}
  {w : Space (n + 1) → ℝ}

theorem FiniteBoxAtlas.neumann_finite_estimate (C : FiniteBoxAtlas ι n D)
    (hD : IsOpen D) (hbD : Bornology.IsBounded D)
    (hw : ContDiff ℝ ∞ w) (hp : ∀ x, 0 < w x) (m : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (u : Sobolev.graph D) (F : WeakArray.graph D m),
      NeumannEquation D w (Sobolev.gradientMap D u) (WeakArray.scalarMap D m F) →
      ∃ U : WeakArray.graph D (m + 2), WeakArray.scalarMap D (m + 2) U = Sobolev.scalarMap D u ∧
        ‖U‖ ≤ M * (‖u‖ + ‖F‖) := by
  obtain ⟨B, hB⟩ := hbD.isCompact_closure.exists_bound_of_continuousOn hw.continuous.continuousOn
  have hwm := hw.continuous.aestronglyMeasurable (μ := volume.restrict D)
  have hwb : ∀ᵐ x ∂volume.restrict D, ‖w x‖ ≤ B :=
    (ae_restrict_mem hD.measurableSet).mono (fun x hx => hB x (subset_closure hx))
  let V := NeumannData.space w hwm hwb m
  let L : V →L[ℝ] WeakPartial.Scalar D := (NeumannData.scalar D m).comp V.subtypeL
  have hreg (x : V) : RawOrder D (m + 2) (L x) := by
    apply C.neumann_finite_order hD hbD hw hp (Sobolev.hasH1Gradient x.val.1)
      (show RawOrder D m (WeakArray.scalarMap D m x.val.2) from ⟨x.val.2, EventuallyEq.rfl⟩)
    exact (NeumannData.mem_space_iff w hwm hwb x.val).mp x.property
  obtain ⟨M, hM, h⟩ := @exists_bounded_lift ↥V inferInstance inferInstance inferInstance
    (n + 1) (m + 2) D hD L hreg
  refine ⟨M, hM, ?_⟩
  intro u F heq
  let x : V := ⟨(u, F), (NeumannData.mem_space_iff w hwm hwb (u, F)).mpr heq⟩
  obtain ⟨U, hU, hnorm⟩ := h x
  refine ⟨U, hU, hnorm.trans (mul_le_mul_of_nonneg_left ?_ hM)⟩
  change max ‖u‖ ‖F‖ ≤ ‖u‖ + ‖F‖
  exact max_le (le_add_of_nonneg_right (norm_nonneg F)) (le_add_of_nonneg_left (norm_nonneg u))

theorem regular_sublevel_neumann_finite_estimate {q : Space (n + 1) → ℝ} {c : ℝ}
    (hq : ContDiff ℝ ∞ q) (hb : Bornology.IsBounded {y | q y < c})
    (hr : ∀ x, q x = c → gradient q x ≠ 0)
    (hw : ContDiff ℝ ∞ w) (hp : ∀ x, 0 < w x) (m : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (u : Sobolev.graph {y | q y < c}) (F : WeakArray.graph {y | q y < c} m),
      NeumannEquation {y | q y < c} w (Sobolev.gradientMap _ u) (WeakArray.scalarMap _ m F) →
      ∃ U : WeakArray.graph {y | q y < c} (m + 2), WeakArray.scalarMap _ (m + 2) U = Sobolev.scalarMap _ u ∧
        ‖U‖ ≤ M * (‖u‖ + ‖F‖) := by
  obtain ⟨k, ⟨C⟩⟩ := exists_regular_sublevel_atlas hq hb hr
  exact C.neumann_finite_estimate (isOpen_lt hq.continuous continuous_const) hb hw hp m

end HotSpots
