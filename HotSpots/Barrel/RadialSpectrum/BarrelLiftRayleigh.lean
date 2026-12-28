import HotSpots.Barrel.RadialSpectrum.BarrelBaseLift
import HotSpots.Core.Interval.SpectralVariance

/-! Centering the actual lifted weak pair gives the upper Rayleigh test. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.WeightedSobolev

theorem first_variance_energy {d : ℕ} {U : Set (Space d)} (W : Weight U)
    [IsFiniteMeasure (volume.restrict U)] [IsProbabilityMeasure W.measure]
    (ho : IsOpen U) (hc : IsPreconnected U)
    (s : CompactSpectrum.OrderedData (Variational.resolvent (scalarMap W)))
    (hz : Variational.formValue (scalarMap W) s 0 = 0) (u : graph W) :
    Variational.formValue (scalarMap W) s 1 *
      ProbabilityVariance.variance W.measure (scalarMap W u) ≤ energy W u u := by
  let c := ∫ x, scalarMap W u x ∂W.measure
  have hg : HasH1Gradient U (fun x => scalarMap W u x - c) (gradientMap W u) := by
    have h := (hasH1Gradient W u).sub (hasH1Gradient_const U c)
    change HasH1Gradient U (fun x => scalarMap W u x - c)
      (fun x => gradientMap W u x - 0) at h
    simpa only [sub_zero] using h
  have h := first_raw_energy_of_integral_zero W ho hc s hz hg
    (ProbabilityVariance.integral_center (Lp.memLp (scalarMap W u)))
  rw [← ProbabilityVariance.variance_eq_centered (Lp.memLp (scalarMap W u))] at h
  simpa only [energy_integral, real_inner_self_eq_norm_sq] using h

end HotSpots.WeightedSobolev

namespace HotSpots.Barrel
open WeightedSobolev

theorem baseLift_rayleigh {k p : ℕ} {D : Set (Space k)} {U : Set (Space (k + p))}
    (V : Weight D) (W : Weight U)
    [IsFiniteMeasure (volume.restrict U)] [IsProbabilityMeasure W.measure]
    (hm : MeasurePreserving (baseMap k p) W.measure V.measure) (hd : SmoothGraphDensity V)
    (ho : IsOpen U) (hc : IsPreconnected U)
    (s : CompactSpectrum.OrderedData (Variational.resolvent (scalarMap W)))
    (hz : Variational.formValue (scalarMap W) s 0 = 0) (u : graph V) :
    Variational.formValue (scalarMap W) s 1 *
      ProbabilityVariance.variance V.measure (scalarMap V u) ≤ energy V u u := by
  have h := first_variance_energy W ho hc s hz (baseLift V W hm hd u)
  have hsq (v : graph V) : ∫ x, scalarMap W (baseLift V W hm hd v) x ^ 2 ∂W.measure =
      ∫ x, scalarMap V v x ^ 2 ∂V.measure := by
    have he := congrArg (fun r : ℝ => r ^ 2) (baseLift_scalar_norm V W hm hd v)
    simpa only [BoundedWeight.l2_norm_sq_integral, Real.norm_eq_abs, sq_abs] using he
  simpa only [ProbabilityVariance.variance, hsq, baseLift_mean, baseLift_energy] using h

end HotSpots.Barrel
