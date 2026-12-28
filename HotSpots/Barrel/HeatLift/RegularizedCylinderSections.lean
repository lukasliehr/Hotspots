import HotSpots.Barrel.HeatLift.RegularizedCylinderLift
import HotSpots.Barrel.HeatLift.RegularizedHeatRawWeak
import HotSpots.Barrel.HeatLift.TimeLiftFiberGradient
import HotSpots.Barrel.HeatLift.RadialTimeWeakFlux
import HotSpots.Barrel.HeatLift.ProductCylinderSections

/-! The actual base heat equation and radial flux identity on every
required almost-everywhere cylinder section of a full weak test. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Metric Filter
open scoped Topology NNReal ENNReal

namespace HotSpots.WeightedSobolev
open Barrel ProductCylinder
variable {d p : ℕ} {D : Set (Space d)} (W : Weight D) (hd : 0 < d)
  (ho : IsOpen D) (hb : Bornology.IsBounded D) (hc : Convex ℝ D) (hn : D.Nonempty)
  {U : Space d → ℝ} {L : ℝ≥0} (hL : LipschitzOnWith L U D) (hUc : ConvexOn ℝ D U)
  (hw : ∀ᵐ x ∂volume.restrict D, (W.density x : ℝ) = Real.exp (-U x))
variable [CompactSpace (closure D)] [IsFiniteMeasure (volume.restrict D)]
local notation "H" => regularizedHeat W hd ho hb hc hn hL hUc hw
local notation "H1" => regularizedHeatFirst W hd ho hb hc hn hL hUc hw
local notation "H2" => regularizedHeatSecond W hd ho hb hc hn hL hUc hw
local notation "J" => regularizedCylinder W hd ho hb hc hn hL hUc hw

theorem regularizedCylinder_base_sections (hW : W.measure = volume.restrict D)
    (lam eps T : ℝ) (f : ScalarL2 W) {r : ℝ≥0} (hr : 0 < r)
    (hpos : ∀ w ∈ ball (0 : Space p) r, 0 < radialTime p T w + eps)
    {G Q : Space (d+p) → Space (d+p)} {q : Space (d+p) → ℝ}
    (hJ : HasH1Gradient (ProductCylinder.domain D (ball (0 : Space p) r)) (J p lam eps T f) G)
    (hq : HasH1Gradient (ProductCylinder.domain D (ball (0 : Space p) r)) q Q) :
    ∀ᵐ w ∂volume.restrict (ball (0 : Space p) r),
      (∫ x in D, inner ℝ (baseMap d p (G (point d p (x,w))))
        (baseMap d p (Q (point d p (x,w))))) =
      ∫ x in D, (lam * J p lam eps T f (point d p (x,w)) -
        closureExtend (H1 lam eps (radialTime p T w) f) x) * q (point d p (x,w)) := by
  have hD : IsBoundedConvexDomain D := ⟨hn,ho,hb,hc⟩
  have hB : IsBoundedConvexDomain (ball (0 : Space p) r) :=
    ⟨⟨0,by simpa only [mem_ball,dist_self] using (show 0 < (r : ℝ) from hr)⟩,
      isOpen_ball,isBounded_ball,convex_ball _ _⟩
  filter_upwards [weak_pair_base_sections hD hB hJ,weak_pair_base_sections hD hB hq,
    ae_restrict_mem isOpen_ball.measurableSet] with w hJw hqw hwB
  have hi := regularizedHeat_weak_raw W hd ho hb hc hn hL hUc hw lam (hpos w hwB) f hJw
    (Eventually.of_forall fun x => timeLift_point _ _ x w) hqw
  rwa [hW] at hi

theorem regularizedCylinder_fiber_sections (hp : 0 < p)
    (lam eps T : ℝ) (f : ScalarL2 W) {r : ℝ≥0} (hr : 0 < r)
    {I : Set ℝ} (hI : IsCompact I) (hcI : Convex ℝ I)
    (hpos : ∀ t ∈ I, 0 < t + eps)
    (hmap : MapsTo (radialTime p T) (closedBall 0 (r : ℝ)) I)
    {G Q : Space (d+p) → Space (d+p)} {q : Space (d+p) → ℝ}
    (hJ : HasH1Gradient (ProductCylinder.domain D (ball (0 : Space p) r)) (J p lam eps T f) G)
    (hq : HasH1Gradient (ProductCylinder.domain D (ball (0 : Space p) r)) q Q)
    {S : Set (Space p)} (hS : IsCompact S) (hSB : S ⊆ ball (0 : Space p) r)
    (hz : ∀ᵐ x ∂volume.restrict D, ∀ᵐ w ∂volume.restrict (ball (0 : Space p) r),
      w ∉ S → q (point d p (x,w)) = 0) :
    ∀ᵐ x ∂volume.restrict D,
      (∫ w in ball (0 : Space p) r, inner ℝ (fiberMap d p (G (point d p (x,w))))
        (fiberMap d p (Q (point d p (x,w))))) =
      ∫ w in ball (0 : Space p) r,
        (closureExtend (H1 lam eps (radialTime p T w) f) x -
          ‖w‖ ^ 2 / (p : ℝ) ^ 2 * closureExtend (H2 lam eps (radialTime p T w) f) x) *
          q (point d p (x,w)) := by
  have hD : IsBoundedConvexDomain D := ⟨hn,ho,hb,hc⟩
  have hB : IsBoundedConvexDomain (ball (0 : Space p) r) :=
    ⟨⟨0,by simpa only [mem_ball,dist_self] using (show 0 < (r : ℝ) from hr)⟩,
      isOpen_ball,isBounded_ball,convex_ball _ _⟩
  obtain ⟨M0,hM0⟩ := regularizedHeat_time_lipschitz W hd ho hb hc hn hL hUc hw lam eps f hI hcI hpos
  obtain ⟨M1,hM1⟩ := regularizedHeatFirst_time_lipschitz W hd ho hb hc hn hL hUc hw lam eps f hI hcI hpos
  have hgrad := timeLift_fiber_gradient_sections hp hD T hr hM0
    (fun t ht => regularizedHeat_deriv W hd ho hb hc hn hL hUc hw lam (hpos t ht) f) hmap hJ
  filter_upwards [hgrad,weak_pair_fiber_sections hD hB hq,hz,ae_restrict_mem ho.measurableSet]
    with x hx hqx hzx hxin
  let X : closure D := ⟨x,subset_closure hxin⟩
  have hi := timeFlux_weak_green hp T hr (continuousMap_eval_lipschitz hM1 X)
    (fun t ht => continuousMap_eval_hasDerivAt
      (regularizedHeatFirst_deriv W hd ho hb hc hn hL hUc hw lam (hpos t ht) f) X)
    hmap hS hSB hqx hzx
  have he : (∫ w in ball (0 : Space p) r, inner ℝ (fiberMap d p (G (point d p (x,w))))
      (fiberMap d p (Q (point d p (x,w))))) =
      ∫ w in ball (0 : Space p) r,
        inner ℝ (timeFlux p T (fun t => H1 lam eps t f X) w)
          (fiberMap d p (Q (point d p (x,w)))) := by
    apply integral_congr_ae
    filter_upwards [hx] with w hwg
    change inner ℝ (fiberMap d p (G (point d p (x,w)))) _ = _
    rw [hwg,closureExtend_apply _ (subset_closure hxin)]
    rfl
  apply he.trans (hi.trans ?_)
  apply integral_congr_ae
  exact Eventually.of_forall fun w => by
    simp only [closureExtend_apply _ (subset_closure hxin)]
    rfl

end HotSpots.WeightedSobolev
