import HotSpots.Foundations.IntervalPerturbedGround

/-! The explicit exponential supersolution and its weighted flux. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology ContDiff
namespace HotSpots.IntervalPerturbation
open RealLine HotSpots.Interval

def exponentialProfile (θ x : ℝ) : ℝ := Real.exp (θ * x)
def exponentialSlope (θ x : ℝ) : ℝ := θ * exponentialProfile θ x
def exponentialFlux (a ε θ x : ℝ) : ℝ := density a ε x * exponentialSlope θ x
def exponentialFluxDerivative (a ε θ x : ℝ) : ℝ :=
  (θ - a - 2 * ε * x) * density a ε x * exponentialSlope θ x

theorem exponentialProfile_smooth (θ : ℝ) : ContDiff ℝ ∞ (exponentialProfile θ) := by
  unfold exponentialProfile
  fun_prop

theorem exponentialProfile_derivative (θ x : ℝ) :
    HasDerivAt (exponentialProfile θ) (exponentialSlope θ x) x := by
  convert ((hasDerivAt_id x).const_mul θ).exp using 1 <;> first | rfl | (simp only [exponentialProfile, exponentialSlope, mul_one, id_eq]; ring)

theorem exponentialSlope_smooth (θ : ℝ) : ContDiff ℝ ∞ (exponentialSlope θ) :=
  contDiff_const.mul (exponentialProfile_smooth θ)

theorem exponentialFlux_smooth (a ε θ : ℝ) : ContDiff ℝ ∞ (exponentialFlux a ε θ) :=
  (density_smooth a ε).mul (exponentialSlope_smooth θ)

theorem exponentialFluxDerivative_smooth (a ε θ : ℝ) :
    ContDiff ℝ ∞ (exponentialFluxDerivative a ε θ) := by
  unfold exponentialFluxDerivative
  exact (((contDiff_const.sub contDiff_const).sub
    ((contDiff_const.mul contDiff_const).mul contDiff_id)).mul (density_smooth a ε)).mul
    (exponentialSlope_smooth θ)

theorem exponentialFlux_derivative (a ε θ x : ℝ) :
    HasDerivAt (exponentialFlux a ε θ) (exponentialFluxDerivative a ε θ x) x := by
  convert (density_hasDerivAt a ε x).mul ((exponentialProfile_derivative θ x).const_mul θ) using 1 <;> first | rfl | (simp only [exponentialFlux, exponentialFluxDerivative, exponentialSlope]; ring)

theorem exponentialProfile_weak {A : ℝ} (hA : 0 < A) (θ : ℝ) :
    HasWeakDerivative (Ioo 0 A) (exponentialProfile θ) (exponentialSlope θ) := by
  apply weakDerivative_of_ac hA.le
    ((exponentialProfile_smooth θ).of_le (by simp) : ContDiff ℝ 1 _).contDiffOn.absolutelyContinuousOnInterval
    (continuous_memLp_interval (exponentialProfile_smooth θ).continuous.continuousOn)
    (continuous_memLp_interval (exponentialSlope_smooth θ).continuous.continuousOn)
  exact Eventually.of_forall fun x => (exponentialProfile_derivative θ x).deriv

theorem exponentialFlux_lower {a ε x : ℝ} (ha : 0 ≤ a) (hε : 0 ≤ ε) (hx : 0 ≤ x) :
    a ^ 2 / 4 * (density a ε x * exponentialProfile (a / 2) x) ≤
      -exponentialFluxDerivative a ε (a / 2) x := by
  have he : -exponentialFluxDerivative a ε (a / 2) x =
      a ^ 2 / 4 * (density a ε x * exponentialProfile (a / 2) x) +
        a * ε * x * density a ε x * exponentialProfile (a / 2) x := by
    unfold exponentialFluxDerivative exponentialSlope
    ring
  rw [he]
  exact le_add_of_nonneg_right (by unfold exponentialProfile density; positivity)

end HotSpots.IntervalPerturbation
