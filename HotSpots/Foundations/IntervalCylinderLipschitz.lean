import HotSpots.Foundations.IntervalCylinderHeat
import HotSpots.Foundations.IntervalSurvivalMonotone
import HotSpots.Foundations.IntervalSourceSigns
import HotSpots.Foundations.HeatLipschitzLimits

/-! Closure regularity transported back to the original continuous interval heat. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped NNReal
namespace HotSpots.Interval
open WeightedSobolev RealLine
variable {A : ℝ} (hA : 0 < A) (W : Weight (domain A))

theorem mixedHeatValue_lipschitz_of_cylinder (t : ℝ≥0) (ht : 0 < t) (f : ScalarL2 W)
    {L : ℝ≥0} {M : ℝ}
    (hrep : ClosureLipschitz (cylinderWeight W) L M
      (Cylinder.mixedHeat hA isOpen_univ zero_transverse_bounded convex_univ univ_nonempty
        (cylinderWeight W) t (castScalar (domain_eq_zeroCylinder A) W f))) :
    LipschitzOnWith L (mixedHeatValue hA W t ht f) (Icc 0 A) := by
  obtain ⟨F, hF, _, he⟩ := hrep
  rw [← mixedHeat_zeroCylinder hA W t f] at he
  have he' : mixedHeat hA W t f =ᵐ[W.measure] F := by
    have hm : (cylinderWeight W).measure = W.measure := Weight.castDomain_measure _ _
    have hh := he.filter_mono (congrArg ae hm).symm.le
    exact hh.mono fun x hx => (castScalar_apply (domain_eq_zeroCylinder A) W _ x).symm.trans hx
  have hpoint {x : ℝ} (hx : x ∈ Icc 0 A) :
      point x ∈ closure (Cylinder.domain A (univ : Set (Space 0))) := by
    rw [← domain_eq_zeroCylinder A, domain_closure hA]
    simpa only [mem_preimage, coordinate_point] using hx
  have hFc : ContinuousOn (F ∘ point) (Icc 0 A) :=
    hF.continuousOn.comp point.continuous.continuousOn (fun _ hx => hpoint hx)
  have hval : EqOn (mixedHeatValue hA W t ht f) (F ∘ point) (Icc 0 A) :=
    continuous_representative_unique hA (mixedHeatValue_continuous hA W t ht f) hFc
      ((mixedHeatValue_ae hA W t ht f).trans
        ((point_restrict (Ioo 0 A)).quasiMeasurePreserving.ae_eq (W.ae_iff.mp he')))
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  rw [hval hx, hval hy]
  have hh := hF.dist_le_mul (point x) (hpoint hx) (point y) (hpoint hy)
  have hdist : dist (point x) (point y) = dist x y := by
    change ‖point x - point y‖ = ‖x - y‖
    exact (congrArg norm (point.map_sub x y)).symm.trans (RealLine.norm_point (x - y))
  exact hh.trans_eq (congrArg (fun r : ℝ => (L : ℝ) * r) hdist)

end HotSpots.Interval
