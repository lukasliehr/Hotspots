import HotSpots.Barrel.HeatLift.RegularizedCylinderResidual
import HotSpots.Barrel.HeatLift.BarrelCylinderZeroTests

/-! The exact cylinder identity applies to every actual outer-trace-zero
test on the original barrel, with no condition at the vertical base wall. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Metric Filter
open scoped Topology NNReal ENNReal

namespace HotSpots.WeightedSobolev
open Barrel ProductCylinder
variable {d p : ℕ} [NeZero p] {D : Set (Space d)} (W : Weight D) (hd : 0 < d)
  (ho : IsOpen D) (hb : Bornology.IsBounded D) (hc : Convex ℝ D) (hn : D.Nonempty)
  {U : Space d → ℝ} {L : ℝ≥0} (hL : LipschitzOnWith L U D) (hUc : ConvexOn ℝ D U)
  (hw : ∀ᵐ x ∂volume.restrict D, (W.density x : ℝ) = Real.exp (-U x))
variable [CompactSpace (closure D)] [IsFiniteMeasure (volume.restrict D)]
local notation "H2" => regularizedHeatSecond W hd ho hb hc hn hL hUc hw
local notation "J" => regularizedCylinder W hd ho hb hc hn hL hUc hw

variable (WB : BaseWeight D) {R : Space d → ℝ}
  (hconc : ConcaveOn ℝ (closure D) R) (hpositive : ∀ x ∈ closure D, 0 < R x)
  [IsProbabilityMeasure (weightedVolume p D R WB.ennDensity)]
  {LR m C : ℝ≥0} (hm : 0 < m) (hR : LipschitzOnWith LR R (closure D))
  (hlower : ∀ x ∈ closure D, (m : ℝ) ≤ R x) (hupper : ∀ x ∈ closure D, R x ≤ (C : ℝ))
local notation "VB" => WB.onBarrel p ho hR.continuousOn
local notation "Tr" => outerTrace (p := p) (by positivity : 0 < p) WB ho hR.continuousOn
  (And.intro hn (And.intro ho (And.intro hb hc))) hconc hpositive
  (fun x hx => hupper x (subset_closure hx))

include hm hlower in
theorem barrel_regularized_weak_residual (hW : W.measure = volume.restrict D) (hp : 0 < p)
    (lam lamp eps T : ℝ) (f : ScalarL2 W) {r : ℝ≥0} (hCr : C < r)
    {I : Set ℝ} (hI : IsCompact I) (hcI : Convex ℝ I)
    (hpos : ∀ t ∈ I, 0 < t + eps)
    (hmap : MapsTo (radialTime p T) (closedBall 0 (r : ℝ)) I)
    {G : Space (d+p) → Space (d+p)}
    (hJ : HasH1Gradient (ProductCylinder.domain D (ball (0 : Space p) r)) (J p lam eps T f) G)
    {q : Space (d+p) → ℝ} {Q : Space (d+p) → Space (d+p)}
    (hq : HasH1Gradient (Barrel.domain p D R) q Q)
    (hz : Tr (ofHasH1Gradient VB hq) = 0) :
    (∫ z in Barrel.domain p D R, inner ℝ (G z) (Q z)) -
      lamp * (∫ z in Barrel.domain p D R, J p lam eps T f z * q z) =
      ∫ z in Barrel.domain p D R,
        ((lam-lamp) * J p lam eps T f z - ‖fiberMap d p z‖ ^ 2 / (p : ℝ) ^ 2 *
          timeLift (fun t => H2 lam eps t f) (radialTime p T) z) * q z := by
  have hD : IsBoundedConvexDomain D := ⟨hn,ho,hb,hc⟩
  have hext := actual_outer_zero_extension hp WB ho hD hconc hpositive hm hR hlower hupper hq hz
  have hsub : ProductCylinder.domain D (ball (0 : Space p) r) ⊆ outerCylinder p D :=
    fun _ hz => hz.1
  have hqext := hext.restrict hsub
  have hR' : ∀ x ∈ D, R x ≤ (C : ℝ) := fun x hx => hupper x (subset_closure hx)
  have hKC := domain_subset_productCylinder (p := p) hR' (show (C : ℝ) ≤ (r : ℝ) from hCr.le)
  have hS : closedBall (0 : Space p) (C : ℝ) ⊆ ball 0 (r : ℝ) :=
    closedBall_subset_ball (show (C : ℝ) < (r : ℝ) from hCr)
  have hzs : ∀ᵐ x ∂volume.restrict D, ∀ᵐ w ∂volume.restrict (ball (0 : Space p) r),
      w ∉ closedBall (0 : Space p) C → (Barrel.domain p D R).indicator q (point d p (x,w)) = 0 :=
    Eventually.of_forall fun x => Eventually.of_forall fun w => zero_extension_fiber_support hR' q x w
  have hi := regularizedCylinder_weak_residual W hd ho hb hc hn hL hUc hw hW hp lam lamp eps T f
    (lt_of_le_of_lt (show 0 ≤ C from zero_le) hCr) hI hcI hpos hmap hJ hqext
    (isCompact_closedBall 0 (C : ℝ)) hS hzs
  rw [zero_extension_gradient_pairing (Barrel.domain_open p ho hR.continuousOn).measurableSet hKC,
    zero_extension_pairing (Barrel.domain_open p ho hR.continuousOn).measurableSet hKC,
    zero_extension_pairing (Barrel.domain_open p ho hR.continuousOn).measurableSet hKC] at hi
  exact hi

end HotSpots.WeightedSobolev
