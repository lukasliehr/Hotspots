import HotSpots.Core.SpectralGap.GaussianBallMarginalGap
import HotSpots.Core.SpectralGap.CoreMarginalConstants

/-! The actual core marginal with A=4, radius 2 sqrt(n), and epsilon=D/n.
Only C1 regularity and the stated first-gradient bound are required. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff NNReal ENNReal

namespace HotSpots.CoreMarginal

theorem radius_pos {n : ℕ} (hn : 0 < n) : 0 < 2 * Real.sqrt (n : ℝ) :=
  mul_pos (by norm_num) (Real.sqrt_pos.mpr (by exact_mod_cast hn))

def probability {n : ℕ} (hn : 0 < n) {D b : ℝ} (hD : 0 < D) {a : Space n → ℝ}
    (ha : ContinuousOn a (ball (0 : Space n) (2 * Real.sqrt (n : ℝ))))
    (hb : ∀ y ∈ ball (0 : Space n) (2 * Real.sqrt (n : ℝ)), a y ∈ Icc 2 b) :
    WeightedSobolev.Weight (ball (0 : Space n) (2 * Real.sqrt (n : ℝ))) :=
  GaussianBall.marginalProbability (radius_pos hn) (by norm_num : (0 : ℝ) < 4)
    (div_nonneg hD.le (Nat.cast_nonneg n)) ha hb

instance probability_isProbability {n : ℕ} (hn : 0 < n) {D b : ℝ} (hD : 0 < D) {a : Space n → ℝ}
    (ha : ContinuousOn a (ball (0 : Space n) (2 * Real.sqrt (n : ℝ))))
    (hb : ∀ y ∈ ball (0 : Space n) (2 * Real.sqrt (n : ℝ)), a y ∈ Icc 2 b) :
    IsProbabilityMeasure (probability hn hD ha hb).measure :=
  GaussianBall.marginalProbability_probability _ _ _ _ _

theorem probability_integral {n : ℕ} (hn : 0 < n) {D b : ℝ} (hD : 0 < D) {a : Space n → ℝ}
    (ha : ContinuousOn a (ball (0 : Space n) (2 * Real.sqrt (n : ℝ))))
    (hb : ∀ y ∈ ball (0 : Space n) (2 * Real.sqrt (n : ℝ)), a y ∈ Icc 2 b)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : Space n → E) :
    (∫ y, F y ∂(probability hn hD ha hb).measure) =
      (∫ y in ball (0 : Space n) (2 * Real.sqrt (n : ℝ)),
        Real.exp (-(‖y‖ ^ 2)) * ConditionalKernel.partition 4 (D / (n : ℝ)) (a y))⁻¹ •
      ∫ y in ball (0 : Space n) (2 * Real.sqrt (n : ℝ)),
        (Real.exp (-(‖y‖ ^ 2)) * ConditionalKernel.partition 4 (D / (n : ℝ)) (a y)) • F y :=
  GaussianBall.marginalProbability_integral _ _ _ _ _ F

theorem parameter_denominator (K : ℝ) (n : ℕ) :
    1 - GaussianBall.gapConstant n * (4 * (K / Real.sqrt (n : ℝ))) ^ 2 / 4 *
      (2 + ((Real.sqrt (n : ℝ))⁻¹)⁻¹) = denominator (16 * K ^ 2) n := by
  rw [inv_inv]
  unfold denominator loss
  rw [mul_pow, div_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  ring

theorem variance_bound {n : ℕ} (hn : 2 ≤ n) {D b K : ℝ} (hD : 0 < D) {a : Space n → ℝ}
    (ha : ContDiffOn ℝ 1 a (ball (0 : Space n) (2 * Real.sqrt (n : ℝ))))
    (hb : ∀ y ∈ ball (0 : Space n) (2 * Real.sqrt (n : ℝ)), a y ∈ Icc 2 b)
    (hK : 0 ≤ K)
    (hg : ∀ y ∈ ball (0 : Space n) (2 * Real.sqrt (n : ℝ)), ‖gradient a y‖ ≤ K / Real.sqrt (n : ℝ))
    (hd : 0 < denominator (16 * K ^ 2) n) :
    ProbabilityVariance.HasVarianceBound (probability (by omega) hD ha.continuousOn hb) (constant (16 * K ^ 2) n) := by
  have hr : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < n by omega))
  have he := parameter_denominator K n
  have hh := GaussianBall.marginal_variance_gap hn (radius_pos (by omega)) (by norm_num : (0 : ℝ) < 4)
    (div_nonneg hD.le (Nat.cast_nonneg n)) ha hb (div_nonneg hK hr.le) hg (inv_pos.mpr hr)
    (show 0 < 1 - GaussianBall.gapConstant n * (4 * (K / Real.sqrt (n : ℝ))) ^ 2 / 4 *
      (2 + ((Real.sqrt (n : ℝ))⁻¹)⁻¹) by rw [he]; exact hd)
  rw [he] at hh
  exact hh

theorem poincare {n : ℕ} (hn : 2 ≤ n) {D b K : ℝ} (hD : 0 < D) {a : Space n → ℝ}
    (ha : ContDiffOn ℝ 1 a (ball (0 : Space n) (2 * Real.sqrt (n : ℝ))))
    (hb : ∀ y ∈ ball (0 : Space n) (2 * Real.sqrt (n : ℝ)), a y ∈ Icc 2 b)
    (hK : 0 ≤ K)
    (hg : ∀ y ∈ ball (0 : Space n) (2 * Real.sqrt (n : ℝ)), ‖gradient a y‖ ≤ K / Real.sqrt (n : ℝ))
    (hd : 0 < denominator (16 * K ^ 2) n)
    {f : Space n → ℝ} {G : Space n → Space n}
    (hf : HasH1Gradient (ball (0 : Space n) (2 * Real.sqrt (n : ℝ))) f G) :
    ProbabilityVariance.variance (probability (by omega) hD ha.continuousOn hb).measure f ≤
      constant (16 * K ^ 2) n * ∫ y, ‖G y‖ ^ 2 ∂(probability (by omega) hD ha.continuousOn hb).measure :=
  variance_bound hn hD ha hb hK hg hd f G hf

end HotSpots.CoreMarginal
