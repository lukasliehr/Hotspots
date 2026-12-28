import HotSpots.Core.SpectralGap.IntervalGroundFluxComparison
import HotSpots.Core.Interval.IntervalFluxRegularity

/-! The normalized interval profile as an actual classical flux pair. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
namespace HotSpots.CoreMixed
open RealLine

def groundClassicalFlux {A : ℝ} (hA : 0 < A) (ε : ℝ) :
    ClassicalFlux A (baseline hA ε) (IntervalPerturbation.density 2 ε)
      (profile hA ε) (slope hA ε) where
  value := profile hA ε
  flux := flux hA ε 2
  value_contDiff := profile_smooth hA ε
  flux_contDiff := flux_smooth hA ε 2
  value_ae := EventuallyEq.rfl
  flux_ae := EventuallyEq.rfl
  value_derivative := by
    intro t ht
    change HasDerivWithinAt (profile hA ε)
      (IntervalPerturbation.density 2 ε t * slope hA ε t / IntervalPerturbation.density 2 ε t) (Icc 0 A) t
    rw [mul_div_cancel_left₀ _ (IntervalPerturbation.density_pos 2 ε t).ne']
    exact ((profile_smooth hA ε).differentiableOn (by norm_num) t ht).hasDerivWithinAt
  flux_derivative := (IntervalPerturbation.ground hA 2 ε).equation

end HotSpots.CoreMixed
