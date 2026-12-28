import HotSpots.Regularity.SmoothHeat.ClassicalHalfBoxFlux
import HotSpots.Regularity.Elliptic.ChartNeumannTransport

/-! The full original Neumann equation gives zero classical flux through
the physical coordinate face of an actual smooth volume chart. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter
open scoped ContDiff

namespace HotSpots
open Rectangles
variable {n : ℕ} {D : Set (Space (n + 1))} {w f : Space (n + 1) → ℝ}
  {Du : Space (n + 1) → Space (n + 1)}

def SmoothVolumeChart.classicalFlux (T : SmoothVolumeChart (n + 1))
    (w : Space (n + 1) → ℝ) (Du : Space (n + 1) → Space (n + 1))
    (y : Space (n + 1)) : Space (n + 1) :=
  T.inverseJacobian y (w (T.homeomorph y) • Du (T.homeomorph y))

theorem SmoothVolumeChart.classicalFlux_regular (T : SmoothVolumeChart (n + 1))
    (hw : ContDiff ℝ 1 w) (hDu : ContDiff ℝ 1 Du) :
    ContDiff ℝ 1 (T.classicalFlux w Du) :=
  (T.inverseJacobian_smooth.of_le (by simp)).clm_apply
    ((hw.comp (T.smooth.of_le (by simp))).smul (hDu.comp (T.smooth.of_le (by simp))))

theorem SmoothVolumeChart.classicalFlux_eq (T : SmoothVolumeChart (n + 1))
    (w : Space (n + 1) → ℝ) (Du : Space (n + 1) → Space (n + 1)) (y : Space (n + 1)) :
    T.classicalFlux w Du y =
      T.ellipticMatrix w y ((T.jacobian y).adjoint (Du (T.homeomorph y))) := by
  simp only [SmoothVolumeChart.classicalFlux, SmoothVolumeChart.ellipticMatrix,
    smul_apply, ContinuousLinearMap.comp_apply,
    T.inverseJacobian_adjoint_jacobian_adjoint, map_smul]

theorem NeumannEquation.chart_classical_flux (he : NeumannEquation D w Du f)
    (T : SmoothVolumeChart (n + 1)) {R : ℝ} (hR : 0 < R)
    (hw : ContDiff ℝ 1 w) (hDu : ContDiff ℝ 1 Du) (hf : Continuous f)
    (hUD : T.homeomorph.symm ⁻¹' halfBox n R ⊆ D)
    (hcover : D ∩ (T.homeomorph.symm ⁻¹' fullBox (n + 1) R) ⊆
      T.homeomorph.symm ⁻¹' halfBox n R) :
    inner ℝ (w (T.homeomorph 0) • Du (T.homeomorph 0))
      ((T.inverseJacobian 0).adjoint (EuclideanSpace.single (Fin.last n) 1)) = 0 := by
  have hflux := halfBox_flux_zero_at_origin hR (T.classicalFlux_regular hw hDu)
    ((hw.continuous.comp T.homeomorph.continuous).mul (hf.comp T.homeomorph.continuous))
    (fun φ => by
      have h := he.chart_test T (halfBox_open n R) (halfBox_bounded n R)
        (hasH1Gradient_test (K := halfBox n R) φ.smooth φ.compact)
        (box_open _ _) (box_bounded _ _) hUD hcover φ.compact φ.supported
        (Eventually.of_forall fun x hx => image_eq_zero_of_notMem_tsupport hx)
      simpa only [T.classicalFlux_eq, Function.comp_def, Pi.mul_apply] using! h)
  calc
    _ = inner ℝ (T.classicalFlux w Du 0) (EuclideanSpace.single (Fin.last n) 1) := by
      rw [SmoothVolumeChart.classicalFlux, ContinuousLinearMap.adjoint_inner_right]
    _ = T.classicalFlux w Du 0 (Fin.last n) := by
      rw [real_inner_comm]
      simp only [EuclideanSpace.inner_single_left, map_one, one_mul]
    _ = 0 := hflux

end HotSpots
