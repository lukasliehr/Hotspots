import HotSpots.Heat.Semigroup.HeatEnergyBounds
import Mathlib.Analysis.Calculus.SmoothSeries

/-! Differentiation of nonnegative exponential series at positive time,
with a proved summable uniform derivative bound away from time zero. -/

noncomputable section
set_option autoImplicit false
open Set Filter
open scoped Topology NNReal

namespace HotSpots.Spectral

theorem exponential_energy_le (q : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    q * Real.exp (-2 * q * δ) ≤ (2 * Real.exp 1 * δ)⁻¹ := by
  have h := Real.mul_exp_neg_le_exp_neg_one (2 * q * δ)
  have hf : q * Real.exp (-2 * q * δ) ≤ Real.exp (-1) / (2 * δ) := by
    apply (le_div_iff₀ (by positivity : 0 < 2 * δ)).mpr
    have he : -(2 * q * δ) = -2 * q * δ := by ring
    rw [he] at h
    nlinarith only [h]
  calc
    _ ≤ _ := hf
    _ = _ := by
      simp only [Real.exp_neg, div_eq_mul_inv, mul_inv_rev]
      ring

theorem exponential_derivative_bound {q δ t : ℝ} (hq : 0 ≤ q) (hδ : 0 < δ) (ht : δ ≤ t) :
    ‖(-2 * q) * Real.exp (-2 * q * t)‖ ≤ 2 * (2 * Real.exp 1 * δ)⁻¹ := by
  have hexp : Real.exp (-2 * q * t) ≤ Real.exp (-2 * q * δ) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left ht (by nlinarith))
  have h := (mul_le_mul_of_nonneg_left hexp hq).trans (exponential_energy_le q hδ)
  rw [Real.norm_eq_abs, abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (by nlinarith) (Real.exp_pos _).le)]
  nlinarith

variable {ι : Type*} (q a : ι → ℝ) (hq : ∀ i, 0 ≤ q i) (ha : ∀ i, 0 ≤ a i) (hs : Summable a)
include hq ha hs

theorem exponential_series_summable {t : ℝ} (ht : 0 ≤ t) :
    Summable (fun i => Real.exp (-2 * q i * t) * a i) := by
  apply Summable.of_nonneg_of_le (fun i => mul_nonneg (Real.exp_pos _).le (ha i)) _ hs
  intro i
  have hi : Real.exp (-2 * q i * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hq i])
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hi (ha i)

theorem exponential_weighted_series_summable {t : ℝ} (ht : 0 < t) :
    Summable (fun i => q i * Real.exp (-2 * q i * t) * a i) := by
  apply Summable.of_nonneg_of_le (fun i => mul_nonneg (mul_nonneg (hq i) (Real.exp_pos _).le) (ha i))
    (fun i => mul_le_mul_of_nonneg_right (exponential_energy_le (q i) ht) (ha i))
    (hs.mul_left ((2 * Real.exp 1 * t)⁻¹))

theorem hasDerivAt_exponential_series {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun r : ℝ => ∑' i, Real.exp (-2 * q i * r) * a i)
      (-2 * ∑' i, q i * Real.exp (-2 * q i * t) * a i) t := by
  let δ := t / 2
  have hδ : 0 < δ := half_pos ht
  have hδt : δ < t := half_lt_self ht
  have hterm (i : ι) (r : ℝ) : HasDerivAt (fun r : ℝ => Real.exp (-2 * q i * r) * a i)
      ((-2 * q i) * Real.exp (-2 * q i * r) * a i) r := by
    convert (((hasDerivAt_id r).const_mul (-2 * q i)).exp.mul_const (a i)) using 1 <;>
      first | rfl | (simp only [id_eq]; ring)
  have hbound (i : ι) (r : ℝ) (hr : r ∈ Ioi δ) :
      ‖(-2 * q i) * Real.exp (-2 * q i * r) * a i‖ ≤
        (2 * (2 * Real.exp 1 * δ)⁻¹) * a i := by
    rw [norm_mul, Real.norm_of_nonneg (ha i)]
    exact mul_le_mul_of_nonneg_right (exponential_derivative_bound (hq i) hδ hr.le) (ha i)
  have hd := hasDerivAt_tsum_of_isPreconnected
    (hs.mul_left (2 * (2 * Real.exp 1 * δ)⁻¹)) isOpen_Ioi (convex_Ioi δ).isPreconnected
    (fun i r _ => hterm i r) hbound hδt
    (exponential_series_summable q a hq ha hs ht.le) hδt
  have he : (∑' i, (-2 * q i) * Real.exp (-2 * q i * t) * a i) =
      -2 * ∑' i, q i * Real.exp (-2 * q i * t) * a i := by
    rw [← tsum_mul_left]
    apply tsum_congr
    intro i
    ring
  rw [he] at hd
  exact hd

end HotSpots.Spectral
