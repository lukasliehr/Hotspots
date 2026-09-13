import HotSpots.Foundations.IntervalSourceFlux
import HotSpots.Foundations.IntervalSurvivalTime
import HotSpots.Foundations.IntervalQuadraticWeight

/-! Spatial monotonicity and endpoint bounds for the actual survival heat. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped Topology NNReal
namespace HotSpots.RealLine

theorem continuous_le_of_ae {A : ℝ} (hA : 0 < A) {F G : ℝ → ℝ}
    (hF : ContinuousOn F (Icc 0 A)) (hG : ContinuousOn G (Icc 0 A))
    (he : ∀ᵐ x ∂volume.restrict (Ioo 0 A), F x ≤ G x) :
    ∀ x ∈ Icc 0 A, F x ≤ G x := by
  have hmax : ContinuousOn (fun x => max (F x) (G x)) (Icc 0 A) :=
    continuous_max.comp_continuousOn (hF.prodMk hG)
  have hi := continuous_representative_unique hA hmax hG
    (he.mono fun _ hx => max_eq_right hx)
  intro x hx
  exact (le_max_left _ _).trans (hi hx).le

end HotSpots.RealLine
namespace HotSpots.Interval
open RealLine WeightedSobolev
variable {A : ℝ} (hA : 0 < A) (W : Weight (domain A))

theorem heatCurveLift_eq_mixedHeatLift (f : ScalarL2 W) {t : ℝ} (ht : 0 < t) :
    heatCurveLift hA W f t = mixedHeatLift hA W t.toNNReal (Real.toNNReal_pos.mpr ht) f := by
  apply mixedInclusion_injective hA W
  change scalarMap W (heatCurveLift hA W f t).val =
    scalarMap W (mixedHeatLift hA W t.toNNReal (Real.toNNReal_pos.mpr ht) f).val
  rw [heatCurveLift_scalar hA W f ht, mixedHeatLift_scalar]
  rfl

def survivalValue (t : ℝ≥0) (ht : 0 < t) : ℝ → ℝ :=
  mixedHeatValue hA W t ht (FiniteMean.oneL2 W.measure)

theorem survivalValue_bounds (t : ℝ≥0) (ht : 0 < t) {x : ℝ} (hx : x ∈ Icc 0 A) :
    survivalValue hA W t ht x ∈ Icc 0 1 := by
  have he := mixedHeatValue_ae hA W t ht (FiniteMean.oneL2 W.measure)
  have hb := (point_restrict (Ioo 0 A)).quasiMeasurePreserving.ae
    (W.ae_iff.mp (survival_bounds hA W t))
  have hc := mixedHeatValue_continuous hA W t ht (FiniteMean.oneL2 W.measure)
  constructor
  · apply continuous_le_of_ae hA continuousOn_const hc ?_ x hx
    filter_upwards [he, hb] with y hy hb
    exact hy.symm ▸ hb.1
  · apply continuous_le_of_ae hA hc continuousOn_const ?_ x hx
    filter_upwards [he, hb] with y hy hb
    exact hy.symm ▸ hb.2

theorem survivalValue_monotone (w : ℝ → ℝ)
    (hIntegral : ∀ F : Space 1 → ℝ, (∫ x, F x ∂W.measure) = ∫ t in Ioo 0 A, w t * F (point t))
    (hw : ContinuousOn w (Icc 0 A)) (hp : ∀ x ∈ Icc 0 A, 0 < w x)
    (t : ℝ≥0) (ht : 0 < t) : MonotoneOn (survivalValue hA W t ht) (Icc 0 A) := by
  let f : ScalarL2 W := FiniteMean.oneL2 W.measure
  have hd : ∀ᵐ x ∂W.measure,
      0 ≤ (-heatCurveDerivative hA W (f) (t : ℝ)) x := by
    filter_upwards [survival_derivative_nonpositive hA W ht,
      Lp.coeFn_neg (heatCurveDerivative hA W (f) (t : ℝ))] with x hx he
    rw [he, Pi.neg_apply]
    exact neg_nonneg.mpr hx
  have hm := source_monotone hA W w hIntegral hw hp
    (heatCurveLift hA W (f) (t : ℝ)).val
    (-heatCurveDerivative hA W (f) (t : ℝ))
    (fun v => by
      rw [inner_neg_left]
      have hh := heatCurveDerivative_weak hA W f (t := (t : ℝ)) ht v
      simpa only [neg_neg] using (congrArg Neg.neg hh).symm) hd
  rw [heatCurveLift_eq_mixedHeatLift hA W f (t := (t : ℝ)) ht] at hm
  simpa only [Real.toNNReal_coe, survivalValue, mixedHeatValue, f] using hm

end HotSpots.Interval
namespace HotSpots.IntervalPerturbation
open HotSpots.Interval

theorem survival_monotone {A : ℝ} (hA : 0 < A) (a ε : ℝ) (t : ℝ≥0) (ht : 0 < t) :
    MonotoneOn (survivalValue hA (boundedDensity hA a ε) t ht) (Icc 0 A) :=
  survivalValue_monotone hA (boundedDensity hA a ε) (density a ε)
    (continuousWeight_integral_ambient hA _ _ _)
    (density_smooth a ε).continuous.continuousOn (fun x _ => density_pos a ε x) t ht

end HotSpots.IntervalPerturbation
