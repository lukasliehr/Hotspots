import HotSpots.Foundations.CylinderMixedHeatOrder
import HotSpots.Foundations.CylinderMixedWeightChange
import HotSpots.Foundations.FormHeatJetNonnegative

/-! Positive-time differentiation and actual weak testing of the mixed cylinder
heat curve, with its strong initial value. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped Topology NNReal
namespace HotSpots.Cylinder
open WeightedSobolev
variable {n : ℕ} {A : ℝ} {B : Set (Space n)} (hA : 0 < A) (ho : IsOpen B)
  (hb : Bornology.IsBounded B) (hc : Convex ℝ B) (hn : B.Nonempty) (W : Weight (domain A B))

def heatCurve (f : ScalarL2 W) (t : ℝ) : ScalarL2 W := mixedHeat hA ho hb hc hn W t.toNNReal f

def heatCurveDerivative (f : ScalarL2 W) (t : ℝ) : ScalarL2 W :=
  Spectral.l2HeatJet (mixedSpectrum hA ho hb hc hn W).basis
    (mixedValue hA ho hb hc hn W) 1 t f

def heatCurveLift (f : ScalarL2 W) (t : ℝ) : mixedSpace hA ho hb hc hn W :=
  Variational.heatJetLift (V := mixedSpace hA ho hb hc hn W) (H := ScalarL2 W)
    (mixedInclusion hA ho hb hc hn W) (mixedSpectrum hA ho hb hc hn W) 0 t f

theorem heatCurve_eq_jet (f : ScalarL2 W) {t : ℝ} (ht : 0 < t) :
    heatCurve hA ho hb hc hn W f t = Spectral.l2HeatJet (mixedSpectrum hA ho hb hc hn W).basis
      (mixedValue hA ho hb hc hn W) 0 t f := by
  symm
  have hh := Spectral.l2HeatJet_zero (mixedSpectrum hA ho hb hc hn W).basis
    (mixedValue hA ho hb hc hn W) (mixedValue_nonneg hA ho hb hc hn W) ht f
  have he : (⟨t, ht.le⟩ : ℝ≥0) = t.toNNReal := by
    ext
    simp only [Real.toNNReal_of_nonneg ht.le]
    rfl
  rw [he] at hh
  exact hh

theorem heatCurve_hasDerivAt (f : ScalarL2 W) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (heatCurve hA ho hb hc hn W f) (heatCurveDerivative hA ho hb hc hn W f t) t := by
  have hh := Spectral.l2HeatJet_deriv (mixedSpectrum hA ho hb hc hn W).basis
    (mixedValue hA ho hb hc hn W)
    (mixedValue_nonneg hA ho hb hc hn W) 0 ht f
  apply hh.congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds ht] with r hr
  exact heatCurve_eq_jet hA ho hb hc hn W f hr

theorem heatCurveLift_scalar (f : ScalarL2 W) {t : ℝ} (ht : 0 < t) :
    scalarMap W (heatCurveLift hA ho hb hc hn W f t).val = heatCurve hA ho hb hc hn W f t := by
  rw [heatCurve_eq_jet hA ho hb hc hn W f ht]
  exact Variational.heatJetLift_scalar_of_nonnegative (V := mixedSpace hA ho hb hc hn W) (H := ScalarL2 W)
    (J := mixedInclusion hA ho hb hc hn W) (s := mixedSpectrum hA ho hb hc hn W)
    (hμ := by intro i; exact mixedValue_nonneg hA ho hb hc hn W i) 0 ht f

theorem heatCurveDerivative_weak (f : ScalarL2 W) {t : ℝ} (ht : 0 < t) (v : mixedSpace hA ho hb hc hn W) :
    inner ℝ (heatCurveDerivative hA ho hb hc hn W f t) (scalarMap W v.val) =
      -energy W (heatCurveLift hA ho hb hc hn W f t).val v.val := by
  have hh := Variational.heatJetLift_weak_of_nonnegative (V := mixedSpace hA ho hb hc hn W) (H := ScalarL2 W)
    (J := mixedInclusion hA ho hb hc hn W) (s := mixedSpectrum hA ho hb hc hn W)
    (hμ := by intro i; exact mixedValue_nonneg hA ho hb hc hn W i) 0 ht f v
  change Variational.energy (subspaceScalarMap W (mixedSpace hA ho hb hc hn W))
    (heatCurveLift hA ho hb hc hn W f t) v =
      -inner ℝ (heatCurveDerivative hA ho hb hc hn W f t) (scalarMap W v.val) at hh
  rw [subspace_variational_energy W (mixedSpace hA ho hb hc hn W)] at hh
  linarith

theorem heatCurve_tendsto_initial (f : ScalarL2 W) :
    Tendsto (heatCurve hA ho hb hc hn W f) (𝓝[>] 0) (𝓝 f) := by
  change Tendsto (fun t : ℝ => mixedHeat hA ho hb hc hn W t.toNNReal f) (𝓝[>] 0) (𝓝 f)
  have hcont : Continuous (fun s : ℝ≥0 => mixedHeat hA ho hb hc hn W s f) :=
    @Variational.heatOperator_continuous (mixedSpace hA ho hb hc hn W) (ScalarL2 W)
      (inferInstance : NormedAddCommGroup (mixedSpace hA ho hb hc hn W))
      (inferInstance : InnerProductSpace ℝ (mixedSpace hA ho hb hc hn W))
      (inferInstance : CompleteSpace (mixedSpace hA ho hb hc hn W))
      (inferInstance : NormedAddCommGroup (ScalarL2 W))
      (inferInstance : InnerProductSpace ℝ (ScalarL2 W))
      (inferInstance : CompleteSpace (ScalarL2 W))
      (mixedInclusion hA ho hb hc hn W) (mixedSpectrum hA ho hb hc hn W)
      (mixed_inclusion_norm_le_one hA ho hb hc hn W) f
  have hh := (hcont.comp continuous_real_toNNReal).tendsto 0
  simpa only [Function.comp_def, heatCurve, Real.toNNReal_zero, mixedHeat_zero, ContinuousLinearMap.id_apply] using
    hh.mono_left nhdsWithin_le_nhds

end HotSpots.Cylinder
