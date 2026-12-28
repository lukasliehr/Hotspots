import HotSpots.Core.Detector.GaussianMixtureRegularity

/-! The exact means and variances of the mixtures in the detector lemma. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set
open scoped NNReal BigOperators

namespace HotSpots.Detector

def varianceLower (δ : ℝ) : ℝ := 4 * (1 - Real.exp (-δ / 2))

def ouVariance (t : ℝ) : ℝ≥0 := Real.toNNReal (4 * (1 - Real.exp (-t / 2)))

def ouMeans {n : ℕ} (t : ℝ) (y : Space n) (i : Fin n) : ℝ := Real.exp (-t / 4) * y i

def ouMixture {n : ℕ} (t : ℝ) (y : Space n) : ℝ → ℝ := mixture (ouMeans t y) (ouVariance t)

theorem varianceLower_pos {δ : ℝ} (hδ : 0 < δ) : 0 < varianceLower δ := by
  have h : Real.exp (-δ / 2) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  unfold varianceLower
  linarith

theorem ouVariance_eq {t : ℝ} (ht : 0 ≤ t) :
    (ouVariance t : ℝ) = 4 * (1 - Real.exp (-t / 2)) := by
  apply Real.coe_toNNReal
  have h : Real.exp (-t / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  linarith

theorem ouVariance_bounds {δ t : ℝ} (hδ : 0 < δ) (ht : δ ≤ t) :
    varianceLower δ ≤ (ouVariance t : ℝ) ∧ (ouVariance t : ℝ) ≤ 4 := by
  rw [ouVariance_eq (hδ.le.trans ht)]
  have h : Real.exp (-t / 2) ≤ Real.exp (-δ / 2) := Real.exp_le_exp.mpr (by linarith)
  unfold varianceLower
  constructor <;> linarith [Real.exp_pos (-t / 2)]

theorem ouMeans_energy {n : ℕ} {t : ℝ} (ht : 0 ≤ t) (y : Space n)
    (hy : ‖y‖ ^ 2 = 4 * (n : ℝ)) : ∑ i, (ouMeans t y i) ^ 2 ≤ 4 * (n : ℝ) := by
  have he : Real.exp (-t / 4) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hs : Real.exp (-t / 4) ^ 2 ≤ 1 := by nlinarith [Real.exp_pos (-t / 4)]
  unfold ouMeans
  simp_rw [mul_pow]
  rw [← Finset.mul_sum, ← EuclideanSpace.real_norm_sq_eq, hy]
  nlinarith

theorem ouMixture_bounds {δ : ℝ} (hδ : 0 < δ) {n : ℕ} (hn : 0 < n)
    {t : ℝ} (ht : δ ≤ t) (y : Space n) (hy : ‖y‖ ^ 2 = 4 * (n : ℝ)) :
    mixtureFloor (varianceLower δ) ≤ ouMixture t y 1 ∧
      (∀ r, |deriv (ouMixture t y) r| ≤ slopeBound (varianceLower δ)) ∧
      (∀ r s, |ouMixture t y r - ouMixture t y s| ≤
        slopeBound (varianceLower δ) * |r - s|) := by
  have hv := ouVariance_bounds hδ ht
  have hvp := varianceLower_pos hδ
  refine ⟨mixture_at_one_lower hn (ouMeans t y) (ouMeans_energy (hδ.le.trans ht) y hy)
    hvp hv.1 hv.2, ?_, ?_⟩
  · exact mixture_deriv_bound hn (ouMeans t y) hvp hv.1 hv.2
  · intro r s
    have h := (mixture_lipschitz hn (ouMeans t y) hvp hv.1 hv.2).dist_le_mul r s
    simpa [Real.dist_eq, ouMixture, NNReal.toReal] using h

end HotSpots.Detector
