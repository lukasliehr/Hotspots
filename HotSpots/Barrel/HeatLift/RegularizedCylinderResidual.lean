import HotSpots.Barrel.HeatLift.RegularizedCylinderSections
import HotSpots.Barrel.HeatLift.ProductCylinderGreenAssembly
import HotSpots.Barrel.HeatLift.ContinuousCylinderTimeLift

/-! The two actual section equations assemble into the exact full
cylinder residual for every compactly fiber-supported full weak test. -/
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
local notation "H1" => regularizedHeatFirst W hd ho hb hc hn hL hUc hw
local notation "H2" => regularizedHeatSecond W hd ho hb hc hn hL hUc hw
local notation "J" => regularizedCylinder W hd ho hb hc hn hL hUc hw

theorem regularizedCylinder_weak_residual (hW : W.measure = volume.restrict D) (hp : 0 < p)
    (lam lamp eps T : ℝ) (f : ScalarL2 W) {r : ℝ≥0} (hr : 0 < r)
    {I : Set ℝ} (hI : IsCompact I) (hcI : Convex ℝ I)
    (hpos : ∀ t ∈ I, 0 < t + eps)
    (hmap : MapsTo (radialTime p T) (closedBall 0 (r : ℝ)) I)
    {G Q : Space (d+p) → Space (d+p)} {q : Space (d+p) → ℝ}
    (hJ : HasH1Gradient (ProductCylinder.domain D (ball (0 : Space p) r)) (J p lam eps T f) G)
    (hq : HasH1Gradient (ProductCylinder.domain D (ball (0 : Space p) r)) q Q)
    {S : Set (Space p)} (hS : IsCompact S) (hSB : S ⊆ ball (0 : Space p) r)
    (hz : ∀ᵐ x ∂volume.restrict D, ∀ᵐ w ∂volume.restrict (ball (0 : Space p) r),
      w ∉ S → q (point d p (x,w)) = 0) :
    (∫ z in ProductCylinder.domain D (ball (0 : Space p) r), inner ℝ (G z) (Q z)) -
      lamp * (∫ z in ProductCylinder.domain D (ball (0 : Space p) r), J p lam eps T f z * q z) =
      ∫ z in ProductCylinder.domain D (ball (0 : Space p) r),
        ((lam-lamp) * J p lam eps T f z - ‖fiberMap d p z‖ ^ 2 / (p : ℝ) ^ 2 *
          timeLift (fun t => H2 lam eps t f) (radialTime p T) z) * q z := by
  let K := ProductCylinder.domain D (ball (0 : Space p) r)
  let A := timeLift (fun t => H1 lam eps t f) (radialTime p T)
  let B := fun z => ‖fiberMap d p z‖ ^ 2 / (p : ℝ) ^ 2 *
    timeLift (fun t => H2 lam eps t f) (radialTime p T) z
  have oK : IsOpen K := ProductCylinder.domain_open ho isOpen_ball
  have bK : Bornology.IsBounded K := ProductCylinder.domain_bounded hb isBounded_ball
  let : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using bK.measure_lt_top (μ := volume)⟩
  obtain ⟨C,hC,hbound⟩ := regularizedHeatJets_compact_bound W hd ho hb hc hn hL hUc hw lam eps f hI hpos
  obtain ⟨_,h1c,h2c⟩ := regularizedHeatJets_continuousOn W hd ho hb hc hn hL hUc hw lam eps f hpos
  have ht := (radialTime_contDiff p T).continuous.continuousOn (s := ball (0 : Space p) r)
  have hm := hmap.mono_left ball_subset_closedBall
  have hA : MemLp A 2 (volume.restrict K) := timeLift_memLp ho hb isOpen_ball isBounded_ball
    subset_closure h1c ht hm (fun t ht => (hbound t ht).2.1)
  have hB : MemLp B 2 (volume.restrict K) := by
    have hc' : Continuous (fun z : Space (d+p) => ‖fiberMap d p z‖ ^ 2 / (p : ℝ) ^ 2) := by fun_prop
    apply MemLp.of_bound ((hc'.continuousOn.mul
      (timeLift_continuousOn subset_closure h2c ht hm)).aestronglyMeasurable oK.measurableSet)
      ((r : ℝ) ^ 2 / (p : ℝ) ^ 2 * C)
    filter_upwards [ae_restrict_mem oK.measurableSet] with z hzK
    have hwR : ‖fiberMap d p z‖ ≤ (r : ℝ) := by
      exact (show ‖fiberMap d p z‖ < (r : ℝ) from by
        simpa only [mem_ball,dist_zero_right,fiberMap_apply] using hzK.2).le
    have hco : ‖fiberMap d p z‖ ^ 2 / (p : ℝ) ^ 2 ≤ (r : ℝ) ^ 2 / (p : ℝ) ^ 2 :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hwR 2) (sq_nonneg _)
    have hval : ‖timeLift (fun t => H2 lam eps t f) (radialTime p T) z‖ ≤ C :=
      (closureExtend_norm_le _ _).trans ((hbound _ (hm hzK.2)).2.2)
    simp only [Pi.mul_apply]
    rw [norm_mul,Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _))]
    exact mul_le_mul hco hval (norm_nonneg _) (div_nonneg (sq_nonneg _) (sq_nonneg _))
  have ha : Integrable (fun z => (lam * J p lam eps T f z - A z) * q z) (volume.restrict K) :=
    ((hJ.1.const_mul lam).sub hA).integrable_mul hq.1
  have hb' : Integrable (fun z => (A z - B z) * q z) (volume.restrict K) :=
    (hA.sub hB).integrable_mul hq.1
  have hbase := regularizedCylinder_base_sections W hd ho hb hc hn hL hUc hw hW lam eps T f hr
    (fun w hw => hpos _ (hm hw)) hJ hq
  have hfiber := regularizedCylinder_fiber_sections W hd ho hb hc hn hL hUc hw hp lam eps T f hr
    hI hcI hpos hmap hJ hq hS hSB hz
  have hbA : ∀ᵐ w ∂volume.restrict (ball (0 : Space p) r),
      (∫ x in D, inner ℝ (baseMap d p (G (point d p (x,w)))) (baseMap d p (Q (point d p (x,w))))) =
      ∫ x in D, (lam * J p lam eps T f (point d p (x,w)) - A (point d p (x,w))) * q (point d p (x,w)) := by
    simpa only [A,timeLift_point] using hbase
  have hfB : ∀ᵐ x ∂volume.restrict D,
      (∫ w in ball (0 : Space p) r, inner ℝ (fiberMap d p (G (point d p (x,w)))) (fiberMap d p (Q (point d p (x,w))))) =
      ∫ w in ball (0 : Space p) r, (A (point d p (x,w)) - B (point d p (x,w))) * q (point d p (x,w)) := by
    simpa only [A,B,timeLift_point,fiberMap_apply,point,ContinuousLinearEquiv.apply_symm_apply] using hfiber
  have hi := block_green_assembly hJ.2.1 hq.2.1 ha hb' hbA hfB
  have hsub := integral_sub (ha.add hb') ((hJ.1.integrable_mul hq.1).const_mul lamp)
  simp only [Pi.add_apply,Pi.mul_apply] at hsub
  rw [hi,← integral_const_mul,← hsub]
  apply integral_congr_ae
  exact Eventually.of_forall fun z => by
    change (lam * J p lam eps T f z - A z) * q z + (A z - B z) * q z -
      lamp * (J p lam eps T f z * q z) = ((lam-lamp) * J p lam eps T f z - B z) * q z
    ring

end HotSpots.WeightedSobolev
