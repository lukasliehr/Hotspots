import HotSpots.UpperBound.EuclideanHeatKernel
import HotSpots.Barrel.OuterTrace.BarrelExponentialCalculus

/-! The explicit Gaussian solves the heat equation, with its actual spatial
gradient and Laplacian. Logarithmic time gives a globally smooth parameter. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Laplacian
open scoped Topology ContDiff
namespace HotSpots.EuclideanHeat

theorem kernel_eq_radial (d : ℕ) {t : ℝ} (ht : 0 < t) :
    kernel d t = Barrel.radialExponential (-((d : ℝ) / 2) * Real.log (4 * Real.pi * t))
      ((4 * t)⁻¹) := by
  funext z
  rw [kernel, Real.rpow_def_of_pos (by positivity), Barrel.radialExponential, ← Real.exp_add]
  congr 1
  ring

theorem kernel_gradient (d : ℕ) {t : ℝ} (ht : 0 < t) (z : Space d) :
    gradient (kernel d t) z = (-1 / (2 * t) * kernel d t z) • z := by
  rw [kernel_eq_radial d ht, Barrel.radialExponential_gradient]
  congr 2
  field_simp
  <;> ring

theorem kernel_laplacian (d : ℕ) {t : ℝ} (ht : 0 < t) (z : Space d) :
    (Δ (kernel d t)) z = (-((d : ℝ) / (2 * t)) + ‖z‖ ^ 2 / (4 * t ^ 2)) * kernel d t z := by
  rw [kernel_eq_radial d ht, Barrel.radialExponential_laplacian]
  congr 1
  field_simp
  <;> ring

theorem kernel_hasDerivAt (d : ℕ) {t : ℝ} (ht : 0 < t) (z : Space d) :
    HasDerivAt (fun s => kernel d s z)
      ((-((d : ℝ) / (2 * t)) + ‖z‖ ^ 2 / (4 * t ^ 2)) * kernel d t z) t := by
  have hc : 4 * Real.pi * t ≠ 0 := by positivity
  have h4 : 4 * t ≠ 0 := by positivity
  have ha := (((hasDerivAt_id t).const_mul (4 * Real.pi)).log hc).const_mul (-((d : ℝ) / 2))
  have hb := ((hasDerivAt_id t).const_mul 4).inv h4
  have hh := (ha.sub (hb.mul_const (‖z‖ ^ 2))).exp
  have he : (fun s => kernel d s z) =ᶠ[𝓝 t]
      (fun s => Real.exp (-((d : ℝ) / 2) * Real.log (4 * Real.pi * s) -
        (4 * s)⁻¹ * ‖z‖ ^ 2)) := by
    filter_upwards [eventually_gt_nhds ht] with s hs
    exact congrFun (kernel_eq_radial d hs) z
  have hcoeff : Real.exp (-((d : ℝ) / 2) * Real.log (4 * Real.pi * t) -
      (4 * t)⁻¹ * ‖z‖ ^ 2) *
      (-((d : ℝ) / 2) * (4 * Real.pi * 1 / (4 * Real.pi * t)) -
        (-(4 * 1) / (4 * t) ^ 2) * ‖z‖ ^ 2) =
      (-((d : ℝ) / (2 * t)) + ‖z‖ ^ 2 / (4 * t ^ 2)) * kernel d t z := by
    rw [kernel_eq_radial d ht]
    unfold Barrel.radialExponential
    field_simp [ht.ne', Real.pi_ne_zero]
    <;> ring
  simpa only [id_eq, Pi.sub_apply, Pi.inv_apply, hcoeff] using hh.congr_of_eventuallyEq he

theorem kernel_heat_equation (d : ℕ) {t : ℝ} (ht : 0 < t) (z : Space d) :
    HasDerivAt (fun s => kernel d s z) ((Δ (kernel d t)) z) t := by
  rw [kernel_laplacian d ht]
  exact kernel_hasDerivAt d ht z

def logKernel (d : ℕ) (q : ℝ × Space d) : ℝ :=
  Real.exp (-((d : ℝ) / 2) * (Real.log (4 * Real.pi) + q.1) -
    Real.exp (-q.1) * ‖q.2‖ ^ 2 / 4)

theorem logKernel_contDiff (d : ℕ) : ContDiff ℝ ∞ (logKernel d) :=
  ((contDiff_const.mul (contDiff_const.add contDiff_fst)).sub
    (((contDiff_fst.neg.exp).mul ((contDiff_norm_sq ℝ).comp contDiff_snd)).div_const 4)).exp

theorem logKernel_eq (d : ℕ) (s : ℝ) (z : Space d) :
    logKernel d (s, z) = kernel d (Real.exp s) z := by
  rw [kernel_eq_radial d (Real.exp_pos s)]
  unfold logKernel Barrel.radialExponential
  rw [Real.log_mul (by positivity) (Real.exp_ne_zero s), Real.log_exp, Real.exp_neg]
  congr 1
  ring

end HotSpots.EuclideanHeat
