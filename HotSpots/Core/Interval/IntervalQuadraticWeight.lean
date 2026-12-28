import HotSpots.Core.Interval.IntervalStrictSpectrum

/-! Actual exponential-quadratic interval densities and the exact uniform
comparison with the linear potential, for every ordered spectral index. -/

noncomputable section
set_option autoImplicit false
open Set
open scoped ContDiff

namespace HotSpots.IntervalPerturbation

open HotSpots.Interval

def density (a ε x : ℝ) : ℝ := Real.exp (-a * x - ε * x ^ 2)

theorem density_smooth (a ε : ℝ) : ContDiff ℝ ∞ (density a ε) := by
  unfold density
  fun_prop

theorem density_pos (a ε x : ℝ) : 0 < density a ε x := Real.exp_pos _

def boundedDensity {A : ℝ} (hA : 0 < A) (a ε : ℝ) : WeightedSobolev.Weight (domain A) :=
  continuousWeight hA (density a ε) (density_smooth a ε).continuous.continuousOn
    (fun x _ => density_pos a ε x)

def mixedValue {A : ℝ} (hA : 0 < A) (a ε : ℝ) (n : ℕ) : ℝ :=
  HotSpots.Interval.mixedValue hA (boundedDensity hA a ε) n

def neumannValue {A : ℝ} (hA : 0 < A) (a ε : ℝ) (n : ℕ) : ℝ :=
  HotSpots.Interval.neumannValue hA (boundedDensity hA a ε) n

theorem density_compare {A ε : ℝ} (a : ℝ) (hε : 0 ≤ ε) {x : ℝ} (hx : x ∈ Icc 0 A) :
    Real.exp (-ε * A ^ 2) * density a 0 x ≤ density a ε x ∧
      density a ε x ≤ density a 0 x := by
  have hsq : x ^ 2 ≤ A ^ 2 := sq_le_sq₀ hx.1 (hx.1.trans hx.2) |>.mpr hx.2
  unfold density
  simp only [zero_mul, sub_zero]
  rw [← Real.exp_add]
  constructor
  · apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_left hsq hε]
  · apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg hε (sq_nonneg x)]

theorem mixedValue_compare {A ε : ℝ} (hA : 0 < A) (a : ℝ) (hε : 0 ≤ ε) (n : ℕ) :
    Real.exp (-ε * A ^ 2) * mixedValue hA a 0 n ≤ mixedValue hA a ε n ∧
      mixedValue hA a ε n ≤ Real.exp (ε * A ^ 2) * mixedValue hA a 0 n := by
  have h := continuous_mixed_weight_compare hA (density a 0) (density a ε)
    (density_smooth a 0).continuous.continuousOn (density_smooth a ε).continuous.continuousOn
    (fun x _ => density_pos a 0 x) (fun x _ => density_pos a ε x)
    (Real.exp_pos (-ε * A ^ 2)) (by norm_num : (0 : ℝ) < 1)
    (fun x hx => (density_compare a hε hx).1)
    (fun x hx => by simpa only [one_mul] using (density_compare a hε hx).2) n
  have he : (1 : ℝ) / Real.exp (-ε * A ^ 2) = Real.exp (ε * A ^ 2) := by
    rw [neg_mul, Real.exp_neg, one_div, inv_inv]
  simpa only [div_one, he, mixedValue, boundedDensity] using h

theorem neumannValue_compare {A ε : ℝ} (hA : 0 < A) (a : ℝ) (hε : 0 ≤ ε) (n : ℕ) :
    Real.exp (-ε * A ^ 2) * neumannValue hA a 0 n ≤ neumannValue hA a ε n ∧
      neumannValue hA a ε n ≤ Real.exp (ε * A ^ 2) * neumannValue hA a 0 n := by
  have h := continuous_neumann_weight_compare hA (density a 0) (density a ε)
    (density_smooth a 0).continuous.continuousOn (density_smooth a ε).continuous.continuousOn
    (fun x _ => density_pos a 0 x) (fun x _ => density_pos a ε x)
    (Real.exp_pos (-ε * A ^ 2)) (by norm_num : (0 : ℝ) < 1)
    (fun x hx => (density_compare a hε hx).1)
    (fun x hx => by simpa only [one_mul] using (density_compare a hε hx).2) n
  have he : (1 : ℝ) / Real.exp (-ε * A ^ 2) = Real.exp (ε * A ^ 2) := by
    rw [neg_mul, Real.exp_neg, one_div, inv_inv]
  simpa only [div_one, he, neumannValue, boundedDensity] using h

theorem mixedValue_strictMono {A : ℝ} (hA : 0 < A) (a ε : ℝ) :
    StrictMono (mixedValue hA a ε) := by
  apply HotSpots.Interval.mixedValue_strictMono hA (density a ε)
    ((density_smooth a ε).of_le (by simp) : ContDiff ℝ 1 (density a ε)).contDiffOn

theorem mixedValue_nonneg {A : ℝ} (hA : 0 < A) (a ε : ℝ) (n : ℕ) :
    0 ≤ mixedValue hA a ε n := HotSpots.Interval.mixedValue_nonneg hA _ n

end HotSpots.IntervalPerturbation
