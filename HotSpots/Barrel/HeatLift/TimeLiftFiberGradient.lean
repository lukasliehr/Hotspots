import HotSpots.Barrel.HeatLift.ProductCylinderFiberSections
import HotSpots.Barrel.HeatLift.LipschitzCylinderTimeLift
import HotSpots.Barrel.HeatLift.RegularizedHeatScalarSlices
import HotSpots.Barrel.HeatLift.RadialTimeFlux

/-! Actual full-gradient sections identify the fiber gradient of the
time lift simultaneously almost everywhere, without selecting time-dependent
representatives of L2 gradients. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Metric Filter
open scoped Topology NNReal

namespace HotSpots.ProductCylinder
open Barrel WeightedSobolev
variable {k p : ℕ} {D : Set (Space k)} [CompactSpace (closure D)]

theorem timeLift_point (F : ℝ → C(closure D,ℝ)) (tau : Space p → ℝ)
    (x : Space k) (w : Space p) :
    timeLift F tau (point k p (x,w)) = closureExtend (F (tau w)) x := by
  simp only [timeLift,baseMap_apply,fiberMap_apply,point,ContinuousLinearEquiv.apply_symm_apply]

theorem timeLift_fiber_gradient_sections (hp : 0 < p) (hD : IsBoundedConvexDomain D)
    (T : ℝ) {r : ℝ≥0} (hr : 0 < r) {I : Set ℝ}
    {F F1 : ℝ → C(closure D,ℝ)} {M : ℝ≥0}
    (hF : LipschitzOnWith M F I)
    (hderiv : ∀ t ∈ I, HasDerivAt F (F1 t) t)
    (hmap : MapsTo (radialTime p T) (closedBall 0 (r : ℝ)) I)
    {G : Space (k+p) → Space (k+p)}
    (hf : HasH1Gradient (domain D (ball (0 : Space p) r)) (timeLift F (radialTime p T)) G) :
    ∀ᵐ x ∂volume.restrict D, ∀ᵐ w ∂volume.restrict (ball (0 : Space p) r),
      fiberMap k p (G (point k p (x,w))) =
        (-closureExtend (F1 (radialTime p T w)) x / (p : ℝ)) • w := by
  have hB : IsBoundedConvexDomain (ball (0 : Space p) r) :=
    ⟨⟨0,by simpa only [mem_ball,dist_self] using (show 0 < (r : ℝ) from hr)⟩,
      isOpen_ball,isBounded_ball,convex_ball _ _⟩
  filter_upwards [weak_pair_fiber_sections hD hB hf,ae_restrict_mem hD.2.1.measurableSet]
    with x hx hxin
  let X : closure D := ⟨x,subset_closure hxin⟩
  let g : ℝ → ℝ := fun t => F t X
  have he : (fun w => timeLift F (radialTime p T) (point k p (x,w))) =
      g ∘ radialTime p T := by
    funext w
    rw [timeLift_point,closureExtend_apply _ (subset_closure hxin)]
    rfl
  rw [he] at hx
  have hglip := (continuousMap_eval_lipschitz hF X).comp
    ((radialTime_lipschitz hp T r).mono ball_subset_closedBall)
    (hmap.mono_left ball_subset_closedBall)
  have hcan := LipschitzAnalysis.hasH1Gradient_of_lipschitzOn_bounded
    isOpen_ball isBounded_ball hglip
  have hgrad := hx.unique hcan isOpen_ball
  filter_upwards [hgrad,ae_restrict_mem isOpen_ball.measurableSet] with w hw hwin
  rw [hw]
  have hg : HasDerivAt g (F1 (radialTime p T w) X) (radialTime p T w) :=
    continuousMap_eval_hasDerivAt (hderiv _ (hmap (ball_subset_closedBall hwin))) X
  rw [radialTime_comp_gradient hp T hg,closureExtend_apply _ (subset_closure hxin)]

end HotSpots.ProductCylinder

