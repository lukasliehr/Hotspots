import HotSpots.Foundations.IntervalMixedHeatOrder
import HotSpots.Foundations.FormHeatJetNonnegative

/-! Positive-time differentiation and actual weak testing of the mixed interval
heat curve, with its strong initial value. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped Topology NNReal
namespace HotSpots.Interval
open WeightedSobolev
variable {A : ℝ} (hA : 0 < A) (W : Weight (domain A))

def heatCurve (f : ScalarL2 W) (t : ℝ) : ScalarL2 W := mixedHeat hA W t.toNNReal f

def heatCurveDerivative (f : ScalarL2 W) (t : ℝ) : ScalarL2 W :=
  Spectral.l2HeatJet (mixedSpectrum hA W).basis
    (mixedValue hA W) 1 t f

def heatCurveLift (f : ScalarL2 W) (t : ℝ) : mixedSpace hA W :=
  Variational.heatJetLift (V := mixedSpace hA W) (H := ScalarL2 W)
    (mixedInclusion hA W) (mixedSpectrum hA W) 0 t f

theorem heatCurve_eq_jet (f : ScalarL2 W) {t : ℝ} (ht : 0 < t) :
    heatCurve hA W f t = Spectral.l2HeatJet (mixedSpectrum hA W).basis
      (mixedValue hA W) 0 t f := by
  symm
  have hh := Spectral.l2HeatJet_zero (mixedSpectrum hA W).basis
    (mixedValue hA W) (mixedValue_nonneg hA W) ht f
  have he : (⟨t, ht.le⟩ : ℝ≥0) = t.toNNReal := by
    ext
    simp only [Real.toNNReal_of_nonneg ht.le]
    rfl
  rw [he] at hh
  exact hh

theorem heatCurve_hasDerivAt (f : ScalarL2 W) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (heatCurve hA W f) (heatCurveDerivative hA W f t) t := by
  have hh := Spectral.l2HeatJet_deriv (mixedSpectrum hA W).basis
    (mixedValue hA W)
    (mixedValue_nonneg hA W) 0 ht f
  apply hh.congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds ht] with r hr
  exact heatCurve_eq_jet hA W f hr

theorem heatCurveLift_scalar (f : ScalarL2 W) {t : ℝ} (ht : 0 < t) :
    scalarMap W (heatCurveLift hA W f t).val = heatCurve hA W f t := by
  rw [heatCurve_eq_jet hA W f ht]
  exact Variational.heatJetLift_scalar_of_nonnegative (V := mixedSpace hA W) (H := ScalarL2 W)
    (J := mixedInclusion hA W) (s := mixedSpectrum hA W)
    (hμ := by intro i; exact mixedValue_nonneg hA W i) 0 ht f

theorem heatCurveDerivative_weak (f : ScalarL2 W) {t : ℝ} (ht : 0 < t) (v : mixedSpace hA W) :
    inner ℝ (heatCurveDerivative hA W f t) (scalarMap W v.val) =
      -energy W (heatCurveLift hA W f t).val v.val := by
  have hh := Variational.heatJetLift_weak_of_nonnegative (V := mixedSpace hA W) (H := ScalarL2 W)
    (J := mixedInclusion hA W) (s := mixedSpectrum hA W)
    (hμ := by intro i; exact mixedValue_nonneg hA W i) 0 ht f v
  change Variational.energy (subspaceScalarMap W (mixedSpace hA W))
    (heatCurveLift hA W f t) v =
      -inner ℝ (heatCurveDerivative hA W f t) (scalarMap W v.val) at hh
  rw [subspace_variational_energy W (mixedSpace hA W)] at hh
  linarith

theorem heatCurve_tendsto_initial (f : ScalarL2 W) :
    Tendsto (heatCurve hA W f) (𝓝[>] 0) (𝓝 f) := by
  change Tendsto (fun t : ℝ => mixedHeat hA W t.toNNReal f) (𝓝[>] 0) (𝓝 f)
  have hh := ((mixedHeat_continuous hA W f).comp continuous_real_toNNReal).tendsto 0
  simpa only [Function.comp_def, heatCurve, Real.toNNReal_zero, mixedHeat_zero, ContinuousLinearMap.id_apply] using
    hh.mono_left nhdsWithin_le_nhds

end HotSpots.Interval
