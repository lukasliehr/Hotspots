import HotSpots.Definitions
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-! The explicit Euclidean heat kernel: positivity, exact mass and tilted
mass, integrability, and smooth spatial dependence. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology ContDiff
namespace HotSpots.EuclideanHeat

def kernel (d : ℕ) (t : ℝ) (z : Space d) : ℝ :=
  (4 * Real.pi * t) ^ (-((d : ℝ) / 2)) * Real.exp (-(4 * t)⁻¹ * ‖z‖ ^ 2)

theorem kernel_eq (d : ℕ) (t : ℝ) (z : Space d) :
    kernel d t z = (4 * Real.pi * t) ^ (-((d : ℝ) / 2)) * Real.exp (-‖z‖ ^ 2 / (4 * t)) := by
  unfold kernel
  congr 2
  ring

theorem kernel_pos (d : ℕ) {t : ℝ} (ht : 0 < t) (z : Space d) : 0 < kernel d t z :=
  mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.exp_pos _)

theorem kernel_contDiff (d : ℕ) (t : ℝ) : ContDiff ℝ ∞ (kernel d t) :=
  contDiff_const.mul (contDiff_const.mul (contDiff_norm_sq ℝ)).exp

theorem gaussian_integral (d : ℕ) {a : ℝ} (ha : 0 < a) :
    (∫ z : Space d, Real.exp (-a * ‖z‖ ^ 2)) = (Real.pi / a) ^ ((d : ℝ) / 2) := by
  simpa only [Space, finrank_euclideanSpace_fin] using
    GaussianFourier.integral_rexp_neg_mul_sq_norm (V := Space d) ha

theorem gaussian_integrable (d : ℕ) {a : ℝ} (ha : 0 < a) :
    Integrable (fun z : Space d => Real.exp (-a * ‖z‖ ^ 2)) volume := by
  by_contra hi
  have hz := integral_undef hi
  rw [gaussian_integral d ha] at hz
  exact (Real.rpow_pos_of_pos (div_pos Real.pi_pos ha) _).ne' hz

theorem kernel_integrable (d : ℕ) {t : ℝ} (ht : 0 < t) : Integrable (kernel d t) volume :=
  (gaussian_integrable d (inv_pos.mpr (by positivity : 0 < 4 * t))).const_mul _

theorem kernel_mass (d : ℕ) {t : ℝ} (ht : 0 < t) : (∫ z, kernel d t z) = 1 := by
  have ha : 0 < 4 * t := by positivity
  have hc : 0 < 4 * Real.pi * t := by positivity
  unfold kernel
  rw [integral_const_mul, gaussian_integral d (inv_pos.mpr ha)]
  have he : Real.pi / (4 * t)⁻¹ = 4 * Real.pi * t := by simp only [div_inv_eq_mul]; ring
  rw [he, Real.rpow_neg hc.le, inv_mul_cancel₀ (Real.rpow_pos_of_pos hc _).ne']

theorem tilted_kernel_mass (d : ℕ) {t θ : ℝ} (ht : 0 < t) (hθ : 0 ≤ θ) :
    (∫ z : Space d, Real.exp (-θ * ‖z‖ ^ 2) * kernel d t z) =
      (1 + 4 * θ * t) ^ (-((d : ℝ) / 2)) := by
  have ha : 0 < 4 * t := by positivity
  have hc : 0 < 4 * Real.pi * t := by positivity
  have hb : 0 < θ + (4 * t)⁻¹ := add_pos_of_nonneg_of_pos hθ (inv_pos.mpr ha)
  have hh : 0 < 1 + 4 * θ * t := by positivity
  have he : (fun z : Space d => Real.exp (-θ * ‖z‖ ^ 2) * kernel d t z) =
      fun z => (4 * Real.pi * t) ^ (-((d : ℝ) / 2)) *
        Real.exp (-(θ + (4 * t)⁻¹) * ‖z‖ ^ 2) := by
    funext z
    rw [kernel, ← mul_assoc, mul_comm (Real.exp _), mul_assoc, ← Real.exp_add]
    congr 2
    ring
  rw [he, integral_const_mul, gaussian_integral d hb, Real.rpow_neg hc.le, mul_comm,
    ← div_eq_mul_inv, ← Real.div_rpow (div_pos Real.pi_pos hb).le hc.le]
  have hr : (Real.pi / (θ + (4 * t)⁻¹)) / (4 * Real.pi * t) = (1 + 4 * θ * t)⁻¹ := by
    field_simp [ha.ne', hc.ne', hb.ne', hh.ne', Real.pi_ne_zero, ht.ne']
    <;> ring
  rw [hr, ← Real.rpow_neg_eq_inv_rpow]

theorem kernel_radial_antitone (d : ℕ) {t : ℝ} (ht : 0 < t) {x y : Space d}
    (hxy : ‖x‖ ≤ ‖y‖) : kernel d t y ≤ kernel d t x := by
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_pos_of_pos (by positivity) _).le
  apply Real.exp_le_exp.mpr
  have hs : ‖x‖ ^ 2 ≤ ‖y‖ ^ 2 := by nlinarith [norm_nonneg x, norm_nonneg y]
  have ha : -(4 * t)⁻¹ ≤ 0 := neg_nonpos.mpr (inv_nonneg.mpr (by positivity))
  exact mul_le_mul_of_nonpos_left hs ha

end HotSpots.EuclideanHeat
