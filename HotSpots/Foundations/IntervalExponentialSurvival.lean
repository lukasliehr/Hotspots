import HotSpots.Foundations.IntervalSmoothBarrier
import HotSpots.Foundations.IntervalExponentialProfile

/-! The explicit exponential survival bound on the reflecting interval. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
open MeasureTheory Set Filter
open scoped Topology NNReal
namespace HotSpots.IntervalPerturbation
open RealLine HotSpots.Interval WeightedSobolev
variable {A : ℝ} (hA : 0 < A) (a ε : ℝ)

def exponentialPair : graph (boundedDensity hA a ε) :=
  ofRealPair (boundedDensity hA a ε) (exponentialProfile_weak hA (a / 2))

theorem exponentialPair_left : weightedLeftTrace hA (boundedDensity hA a ε) (exponentialPair hA a ε) = 1 := by
  have he := weightedRepresentative_eq hA (boundedDensity hA a ε) (exponentialPair hA a ε)
    (exponentialProfile_smooth (a / 2)).continuous.continuousOn
    (ofRealPair_scalar _ (exponentialProfile_weak hA (a / 2))).symm
  have hh := he ⟨le_rfl, hA.le⟩
  change weightedRepresentative hA (boundedDensity hA a ε) (exponentialPair hA a ε) 0 = 1
  simpa only [exponentialProfile, mul_zero, Real.exp_zero] using hh

theorem exponentialPair_initial (ha : 0 ≤ a) :
    ∀ᵐ x ∂(boundedDensity hA a ε).measure,
      1 ≤ scalarMap (boundedDensity hA a ε) (exponentialPair hA a ε) x := by
  have he := scalar_ofHasH1Gradient (boundedDensity hA a ε)
    (weakDerivative_iff_gradient.mp (exponentialProfile_weak hA (a / 2)))
  filter_upwards [he, (boundedDensity hA a ε).ae_iff.mpr (ae_restrict_mem (domain_open A).measurableSet)] with x hx hxD
  rw [show scalarMap (boundedDensity hA a ε) (exponentialPair hA a ε) x =
    exponentialProfile (a / 2) (coordinate x) from hx]
  exact Real.one_le_exp (mul_nonneg (by positivity) hxD.1.le)

theorem exponentialPair_weak (ha : 0 ≤ a) (hε : 0 ≤ ε)
    (v : mixedSpace hA (boundedDensity hA a ε))
    (hv : ∀ᵐ x ∂(boundedDensity hA a ε).measure, 0 ≤ scalarMap (boundedDensity hA a ε) v.val x) :
    a ^ 2 / 4 * inner ℝ (scalarMap (boundedDensity hA a ε) (exponentialPair hA a ε))
      (scalarMap (boundedDensity hA a ε) v.val) ≤
        energy (boundedDensity hA a ε) (exponentialPair hA a ε) v.val := by
  apply smooth_flux_lower_bound hA (boundedDensity hA a ε) (density a ε)
    (continuousWeight_integral_ambient hA _ _ _) (a ^ 2 / 4)
    (exponentialProfile_weak hA (a / 2)) (exponentialProfile_smooth (a / 2)).continuous.continuousOn
    (density_smooth a ε).continuous.continuousOn
    (p := exponentialFlux a ε (a / 2)) (p' := exponentialFluxDerivative a ε (a / 2))
    ((exponentialFlux_smooth a ε (a / 2)).of_le (by simp) : ContDiff ℝ 1 _).contDiffOn.absolutelyContinuousOnInterval
    (exponentialFluxDerivative_smooth a ε (a / 2)).continuous.continuousOn
    (fun _ _ => rfl) (Eventually.of_forall fun x => (exponentialFlux_derivative a ε (a / 2) x).deriv)
    ?_ (fun x hx => exponentialFlux_lower ha hε hx.1) v hv
  unfold exponentialFlux exponentialSlope exponentialProfile density
  positivity

theorem survival_exponential_bound (ha : 0 ≤ a) (hε : 0 ≤ ε)
    (t : ℝ≥0) (ht : 0 < t) {x : ℝ} (hx : x ∈ Icc 0 A) :
    survivalValue hA (boundedDensity hA a ε) t ht x ≤
      Real.exp (a * A / 2 - a ^ 2 * (t : ℝ) / 4) := by
  let W := boundedDensity hA a ε
  let f : ScalarL2 W := FiniteMean.oneL2 W.measure
  have hh := survival_le_exponential_barrier hA W (exponentialPair hA a ε) (a ^ 2 / 4)
    (exponentialPair_initial hA a ε ha) (by rw [exponentialPair_left]; norm_num)
    (exponentialPair_weak hA a ε ha hε) (t := (t : ℝ)) ht
  change ∀ᵐ y ∂W.measure, mixedHeat hA W ((t : ℝ).toNNReal) f y ≤
    Real.exp (-(a ^ 2 / 4) * (t : ℝ)) * scalarMap W (exponentialPair hA a ε) y at hh
  rw [Real.toNNReal_coe] at hh
  have he : ∀ᵐ y ∂volume.restrict (Ioo 0 A),
      survivalValue hA W t ht y ≤ Real.exp (-(a ^ 2 / 4) * (t : ℝ)) * exponentialProfile (a / 2) y := by
    have hraw := (point_restrict (Ioo 0 A)).quasiMeasurePreserving.ae (W.ae_iff.mp hh)
    filter_upwards [hraw, mixedHeatValue_ae hA W t ht f,
      ofRealPair_scalar W (exponentialProfile_weak hA (a / 2))] with y hy hv he
    change scalarMap W (exponentialPair hA a ε) (point y) = exponentialProfile (a / 2) y at he
    change survivalValue hA W t ht y = (mixedHeat hA W t f) (point y) at hv
    rw [hv, ← he]
    exact hy
  have hc : ContinuousOn (fun y => Real.exp (-(a ^ 2 / 4) * (t : ℝ)) * exponentialProfile (a / 2) y) (Icc 0 A) :=
    continuousOn_const.mul (exponentialProfile_smooth (a / 2)).continuous.continuousOn
  apply (continuous_le_of_ae hA
    (mixedHeatValue_continuous hA W t ht (FiniteMean.oneL2 W.measure)) hc he x hx).trans
  unfold exponentialProfile
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith [mul_le_mul_of_nonneg_left hx.2 ha]

end HotSpots.IntervalPerturbation
