import HotSpots.Core.Normalization.CoreProductGap
import HotSpots.Core.Normalization.IntervalGroundClassicalFlux
import HotSpots.Core.SpectralGap.CoreMixedTest
import HotSpots.Barrel.OuterTrace.ClosureOrderBounds

/-! The reference product ground is the stipulated endpoint-normalized interval profile. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter Metric
namespace HotSpots.CoreProduct
open WeightedSobolev Cylinder ProductCylinderWeight
variable {n : ℕ} {A R : ℝ} (hA : 0 < A) (ε : ℝ) (hn : 0 < n) (hR : 0 < R)

def groundVector : mixedSpace hA isOpen_ball isBounded_ball (convex_ball _ _)
    (nonempty_ball.mpr hR) (weight hA ε hn hR) :=
  CoreMixed.test hA isOpen_ball isBounded_ball (convex_ball _ _) (nonempty_ball.mpr hR) (weight hA ε hn hR) ε

theorem groundVector_scalar : scalarMap (weight hA ε hn hR) (groundVector hA ε hn hR).val =ᵐ[
    (weight hA ε hn hR).measure] axialLift n (CoreMixed.profile hA ε) :=
  CoreMixed.test_scalar hA isOpen_ball isBounded_ball (convex_ball _ _) (nonempty_ball.mpr hR) _ ε

theorem groundVector_nonzero : scalarMap (weight hA ε hn hR) (groundVector hA ε hn hR).val ≠ 0 := by
  let W := weight hA ε hn hR
  intro hz
  have he : axialLift n (CoreMixed.profile hA ε) =ᵐ[volume.restrict (domain A (ball (0 : Space n) R))]
      (fun _ => 0) := W.ae_iff.mp (by
    filter_upwards [groundVector_scalar hA ε hn hR, Lp.coeFn_zero ℝ 2 W.measure] with z he hzero
    rw [← he, hz, hzero]
    rfl)
  have hEq := DomainBasics.continuous_representatives_agree (domain_open isOpen_ball)
    (axialLift_continuousOn_closure (CoreMixed.profile_smooth hA ε).continuousOn) continuousOn_const he
  have hpoint : Cylinder.point n (A / 2, (0 : Space n)) ∈ domain A (ball (0 : Space n) R) := by
    change Cylinder.coordinate n (Cylinder.point n (A / 2, (0 : Space n))) ∈ Ioo 0 A ×ˢ ball 0 R
    rw [Cylinder.coordinate_point]
    exact ⟨⟨by linarith, by linarith⟩, mem_ball_self hR⟩
  have hzero := hEq (subset_closure hpoint)
  have hpos := CoreMixed.profile_positive hA ε (x := A / 2) ⟨by linarith, by linarith⟩
  have hval : CoreMixed.profile hA ε (A / 2) = 0 := by
    simpa only [axialLift, cylinder_point_axial] using hzero
  linarith

theorem groundVector_eigen :
    Variational.IsEigenfunction (mixedInclusion hA isOpen_ball isBounded_ball (convex_ball _ _)
      (nonempty_ball.mpr hR) (weight hA ε hn hR)) (CoreMixed.baseline hA ε)
      (groundVector hA ε hn hR) := by
  let WB := GaussianBall.weight n hn hR
  let WI := intervalWeight hA 2 ε
  let W := weight hA ε hn hR
  let : IsFiniteMeasure (volume.restrict (ball (0 : Space n) R)) :=
    ⟨by simpa using (isBounded_ball (x := (0 : Space n)) (r := R)).measure_lt_top (μ := volume)⟩
  let hd : SmoothGraphDensity WB := smoothGraphDensity_convex WB isOpen_ball isBounded_ball
    (convex_ball _ _) (nonempty_ball.mpr hR)
  let c := CoreMixed.groundClassicalFlux hA ε
  let P := productMixedVector hA isOpen_ball isBounded_ball (convex_ball _ _) (nonempty_ball.mpr hR)
    WI WB (IntervalPerturbation.density_smooth 2 ε).continuous.continuousOn
    (fun t _ => IntervalPerturbation.density_pos 2 ε t) c hd (constantOne WB) (CoreMixed.profile_zero hA ε)
  have hp := productMixedVector_scalar hA isOpen_ball isBounded_ball (convex_ball _ _) (nonempty_ball.mpr hR)
    WI WB (IntervalPerturbation.density_smooth 2 ε).continuous.continuousOn
    (fun t _ => IntervalPerturbation.density_pos 2 ε t) c hd (constantOne WB) (CoreMixed.profile_zero hA ε)
  have hconst : scalarMap WB (constantOne WB) =ᵐ[WB.measure] fun _ => 1 := by
    rw [constantOne_scalar]
    exact FiniteMean.oneL2_ae WB.measure
  have ht := (measurePreserving_snd (μ := WI.measure) (ν := WB.measure)).comp (coordinate_weighted WI WB)
  have hps : scalarMap W P.val =ᵐ[W.measure] axialLift n (CoreMixed.profile hA ε) := by
    filter_upwards [hp, ht.quasiMeasurePreserving.ae hconst] with z hz hcz
    change scalarMap W P.val z = _ at hz
    change scalarMap WB (constantOne WB) (transverse n z) = 1 at hcz
    rw [hz, hcz, mul_one]
    rfl
  have hPg : P = groundVector hA ε hn hR := by
    apply mixed_inclusion_injective hA isOpen_ball isBounded_ball (convex_ball _ _) (nonempty_ball.mpr hR) W
    exact Lp.ext (hps.trans (groundVector_scalar hA ε hn hR).symm)
  have hne : mixedInclusion hA isOpen_ball isBounded_ball (convex_ball _ _) (nonempty_ball.mpr hR) W P ≠ 0 := by
    rw [hPg]
    exact groundVector_nonzero hA ε hn hR
  have hh := productMixedVector_eigen hA isOpen_ball isBounded_ball (convex_ball _ _) (nonempty_ball.mpr hR)
    WI WB (IntervalPerturbation.density_smooth 2 ε).continuous.continuousOn
    (fun t _ => IntervalPerturbation.density_pos 2 ε t)
    (intervalScale hA 2 ε) (intervalScale_pos hA 2 ε) (intervalWeight_eq_scale hA 2 ε) c
    (CoreMixed.profile_zero hA ε) (CoreMixed.flux_right hA ε 2) hd (constantOne WB)
    (constantOne_eigenfunction WB isOpen_ball (nonempty_ball.mpr hR)) hne
  change Variational.IsEigenfunction (mixedInclusion _ _ _ _ _ W) (CoreMixed.baseline hA ε + 0) P at hh
  simpa only [add_zero, hPg] using hh

end HotSpots.CoreProduct
