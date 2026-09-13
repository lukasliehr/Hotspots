import HotSpots.Foundations.GaussianMeasureL2

/-! The explicit quadratic-exponential heat barrier on a ball. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Laplacian
open scoped Topology ContDiff
namespace HotSpots.EuclideanHeat

def interiorBarrier (d : ℕ) (θ R t : ℝ) (x : Space d) : ℝ :=
  Real.exp (-θ * R ^ 2 - (d : ℝ) / 2 * Real.log (1 - 4 * θ * t) +
    θ * ‖x‖ ^ 2 / (1 - 4 * θ * t))

theorem interiorBarrier_eq_radial (d : ℕ) (θ R t : ℝ) :
    interiorBarrier d θ R t = Barrel.radialExponential
      (-θ * R ^ 2 - (d : ℝ) / 2 * Real.log (1 - 4 * θ * t)) (-θ / (1 - 4 * θ * t)) := by
  funext x
  unfold interiorBarrier Barrel.radialExponential
  congr 1
  ring

theorem interiorBarrier_contDiff (d : ℕ) (θ R t : ℝ) :
    ContDiff ℝ ∞ (interiorBarrier d θ R t) := by
  rw [interiorBarrier_eq_radial]
  exact Barrel.radialExponential_contDiff _ _

theorem interiorBarrier_laplacian (d : ℕ) (θ R t : ℝ) (x : Space d) :
    (Δ (interiorBarrier d θ R t)) x =
      (2 * d * θ / (1 - 4 * θ * t) + 4 * θ ^ 2 * ‖x‖ ^ 2 / (1 - 4 * θ * t) ^ 2) *
        interiorBarrier d θ R t x := by
  rw [interiorBarrier_eq_radial, Barrel.radialExponential_laplacian]
  congr 1
  simp only [div_eq_mul_inv, ← inv_pow]
  ring

theorem interiorBarrier_hasDerivAt (d : ℕ) (θ R : ℝ) {t : ℝ}
    (ht : 1 - 4 * θ * t ≠ 0) (x : Space d) :
    HasDerivAt (fun s => interiorBarrier d θ R s x)
      ((2 * d * θ / (1 - 4 * θ * t) + 4 * θ ^ 2 * ‖x‖ ^ 2 / (1 - 4 * θ * t) ^ 2) *
        interiorBarrier d θ R t x) t := by
  have hv := (hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id t).const_mul (4 * θ))
  have hh := (((hasDerivAt_const t (-θ * R ^ 2)).sub
    ((hv.log ht).const_mul ((d : ℝ) / 2))).add ((hv.inv ht).const_mul (θ * ‖x‖ ^ 2))).exp
  dsimp only [Pi.sub_apply, Pi.add_apply, Pi.inv_apply, id_eq] at hh
  convert hh using 1
  · funext s
    unfold interiorBarrier
    congr 1 <;> ring
  · unfold interiorBarrier
    simp only [div_eq_mul_inv, ← inv_pow]
    ring

theorem interiorBarrier_heat_equation (d : ℕ) (θ R : ℝ) {t : ℝ}
    (ht : 1 - 4 * θ * t ≠ 0) (x : Space d) :
    HasDerivAt (fun s => interiorBarrier d θ R s x) ((Δ (interiorBarrier d θ R t)) x) t := by
  rw [interiorBarrier_laplacian]
  exact interiorBarrier_hasDerivAt d θ R ht x

theorem interiorBarrier_positive (d : ℕ) (θ R t : ℝ) (x : Space d) :
    0 < interiorBarrier d θ R t x := Real.exp_pos _

theorem interiorBarrier_boundary (d : ℕ) {θ R t : ℝ} (hθ : 0 ≤ θ) (ht : 0 ≤ t)
    (hv : 0 < 1 - 4 * θ * t) {x : Space d} (hx : ‖x‖ = R) :
    1 ≤ interiorBarrier d θ R t x := by
  apply Real.one_le_exp_iff.mpr
  have hv1 : 1 - 4 * θ * t ≤ 1 := by nlinarith
  have hl : Real.log (1 - 4 * θ * t) ≤ 0 := Real.log_nonpos hv.le hv1
  have hfrac : θ * R ^ 2 ≤ θ * R ^ 2 / (1 - 4 * θ * t) :=
    (le_div_iff₀ hv).mpr (mul_le_of_le_one_right (mul_nonneg hθ (sq_nonneg R)) hv1)
  rw [hx]
  nlinarith [mul_nonpos_of_nonneg_of_nonpos (div_nonneg (Nat.cast_nonneg d) (by norm_num : (0 : ℝ) ≤ 2)) hl]

theorem interiorBarrier_terminal (d : ℕ) {T R : ℝ} (hT : 0 < T) (hR : R ^ 2 = 4 * d) :
    interiorBarrier d (1 / (8 * T)) R T 0 =
      Real.exp (-(d : ℝ) * (1 / (2 * T) - Real.log 2 / 2)) := by
  have hv : 1 - 4 * (1 / (8 * T)) * T = (2 : ℝ)⁻¹ := by field_simp; ring
  unfold interiorBarrier
  rw [hv, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, zero_div, add_zero,
    Real.log_inv, hR]
  congr 1
  field_simp
  <;> ring

end HotSpots.EuclideanHeat
