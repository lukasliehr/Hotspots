import HotSpots.Core.SpectralGap.IntervalGroundFluxComparison
import HotSpots.Core.SpectralGap.CylinderMixedFiberGreen
import HotSpots.Core.SpectralGap.CylinderWeightedFubini

/-! The actual interval-ground test in the mixed cylinder and its sectionwise flux identity. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter
open scoped NNReal ENNReal

namespace HotSpots.CoreMixed

open Cylinder WeightedSobolev

variable {n : ℕ} {A : ℝ} {B : Set (Space n)} (hA : 0 < A) (ho : IsOpen B)
  (hb : Bornology.IsBounded B) (hc : Convex ℝ B) (hn : B.Nonempty)
  (W : Weight (domain A B)) (ε : ℝ)

def test : mixedSpace hA ho hb hc hn W :=
  axialTest hA ho hb hc hn W (profile_smooth hA ε).continuousOn (slope_smooth hA ε).continuousOn
    (fun _ hx => profile_derivative hA ε hx) (profile_zero hA ε)

theorem test_scalar : scalarMap W (test hA ho hb hc hn W ε).val =ᵐ[W.measure] axialLift n (profile hA ε) :=
  axialTest_scalar hA ho hb hc hn W _ _ _ _

theorem test_gradient : gradientMap W (test hA ho hb hc hn W ε).val =ᵐ[W.measure] axialGradient n (slope hA ε) :=
  axialTest_gradient hA ho hb hc hn W _ _ _ _

theorem test_energy (u : graph W) : energy W (test hA ho hb hc hn W ε).val u =
    ∫ z, slope hA ε (axial n z) * axial n (gradientMap W u z) ∂W.measure := by
  rw [energy_integral]
  apply integral_congr_ae
  filter_upwards [test_gradient hA ho hb hc hn W ε] with z hz
  rw [hz, axialGradient, real_inner_smul_left, ← real_inner_comm (axis n) (gradientMap W u z), inner_axis]

theorem test_pairing (u : graph W) : inner ℝ (scalarMap W (test hA ho hb hc hn W ε).val) (scalarMap W u) =
    ∫ z, profile hA ε (axial n z) * scalarMap W u z ∂W.measure := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [test_scalar hA ho hb hc hn W ε] with z hz
  simp [hz, axialLift, RCLike.inner_apply, mul_comm]

theorem fiber_flux_identity (a : Space n → ℝ) (u : mixedSpace hA ho hb hc hn W) :
    ∀ᵐ y ∂volume.restrict B,
      (∫ x in Ioo 0 A, axial n (gradientMap W u.val (point n (x, y))) * flux hA ε (a y) x) =
        ∫ x in Ioo 0 A, scalarMap W u.val (point n (x, y)) *
          (baseline hA ε * profile hA ε x + (a y - 2) * slope hA ε x) *
          IntervalPerturbation.density (a y) ε x := by
  filter_upwards [mixed_all_fiber_green hA ho hb hc hn W u] with y hy
  have hac : AbsolutelyContinuousOnInterval (flux hA ε (a y)) 0 A := by
    apply ContDiffOn.absolutelyContinuousOnInterval
    simpa only [uIcc_of_le hA.le] using flux_smooth hA ε (a y)
  rw [hy _ hac (flux_right hA ε (a y)), ← integral_neg]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  rw [(flux_derivative hA ε (a y) hx).deriv]
  ring

end HotSpots.CoreMixed
