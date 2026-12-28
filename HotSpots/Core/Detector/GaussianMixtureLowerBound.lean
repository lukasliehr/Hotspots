import HotSpots.Core.Detector.GaussianUniformSlope

/-! A dimension independent lower bound for finite Gaussian mixtures with bounded mean energy. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set
open scoped NNReal BigOperators

namespace HotSpots.Detector

def mixture {n : ℕ} (m : Fin n → ℝ) (v : ℝ≥0) (r : ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i, gaussianPDFReal (m i) v r

theorem exp_tangent (x c : ℝ) : Real.exp c * (1 + x - c) ≤ Real.exp x := by
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (x - c)) (Real.exp_pos c).le
  rw [← Real.exp_add, add_sub_cancel] at h
  have he : 1 + x - c = x - c + 1 := by ring
  rw [he]
  exact h

theorem exp_sum_lower {n : ℕ} (z : Fin n → ℝ) (c : ℝ)
    (hz : (n : ℝ) * c ≤ ∑ i, z i) :
    (n : ℝ) * Real.exp c ≤ ∑ i, Real.exp (z i) := by
  have h₁ := Finset.sum_le_sum (s := Finset.univ) (fun i _ => exp_tangent (z i) c)
  have h₂ : (n : ℝ) ≤ ∑ i, (1 + z i - c) := by
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    linarith
  rw [← Finset.mul_sum] at h₁
  have h₃ := mul_le_mul_of_nonneg_left h₂ (Real.exp_pos c).le
  nlinarith

theorem shifted_mean_energy {n : ℕ} (m : Fin n → ℝ)
    (hm : ∑ i, (m i) ^ 2 ≤ 4 * (n : ℝ)) :
    ∑ i, (1 - m i) ^ 2 ≤ 10 * (n : ℝ) := by
  have h := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => (show (1 - m i) ^ 2 ≤ 2 + 2 * (m i) ^ 2 by nlinarith [sq_nonneg (1 + m i)]))
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum] at h
  linarith

def mixtureFloor (vmin : ℝ) : ℝ :=
  (Real.sqrt (8 * Real.pi))⁻¹ * Real.exp (-5 / vmin)

theorem mixtureFloor_pos (vmin : ℝ) : 0 < mixtureFloor vmin := by
  unfold mixtureFloor
  positivity

theorem mixture_at_one_lower {n : ℕ} (hn : 0 < n) (m : Fin n → ℝ)
    (hm : ∑ i, (m i) ^ 2 ≤ 4 * (n : ℝ)) {vmin : ℝ} (hvmin : 0 < vmin)
    {v : ℝ≥0} (hvl : vmin ≤ v) (hvu : (v : ℝ) ≤ 4) :
    mixtureFloor vmin ≤ mixture m v 1 := by
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hv : 0 < (v : ℝ) := hvmin.trans_le hvl
  have hdiv : (∑ i, (1 - m i) ^ 2) / (2 * (v : ℝ)) ≤ (10 * (n : ℝ)) / (2 * vmin) :=
    div_le_div₀ (by positivity) (shifted_mean_energy m hm) (by positivity) (by linarith)
  have hz : (n : ℝ) * (-5 / vmin) ≤ ∑ i, (-(1 - m i) ^ 2 / (2 * (v : ℝ))) := by
    rw [← Finset.sum_div, Finset.sum_neg_distrib]
    have he : (10 * (n : ℝ)) / (2 * vmin) = -((n : ℝ) * (-5 / vmin)) := by ring
    rw [he] at hdiv
    simp only [neg_div] at *
    linarith
  have hs := exp_sum_lower (fun i => -(1 - m i) ^ 2 / (2 * (v : ℝ))) (-5 / vmin) hz
  have havg : Real.exp (-5 / vmin) ≤
      (n : ℝ)⁻¹ * ∑ i, Real.exp (-(1 - m i) ^ 2 / (2 * (v : ℝ))) := by
    have h := mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr hnR.le)
    simpa only [← mul_assoc, inv_mul_cancel₀ hnR.ne', one_mul] using h
  have hc : (Real.sqrt (8 * Real.pi))⁻¹ ≤ (Real.sqrt (2 * Real.pi * v))⁻¹ := by
    apply inv_anti₀ (by positivity : 0 < Real.sqrt (2 * Real.pi * v))
    apply Real.sqrt_le_sqrt
    nlinarith [Real.pi_pos]
  have h := mul_le_mul hc havg (Real.exp_pos _).le (by positivity)
  unfold mixtureFloor mixture gaussianPDFReal
  rw [← Finset.mul_sum]
  nlinarith

end HotSpots.Detector
