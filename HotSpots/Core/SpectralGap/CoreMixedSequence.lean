import HotSpots.Core.SpectralGap.CoreMixedAsymptotics

/-! The actual mixed eigenvalue sequence on B(0,2 sqrt(n)), with epsilon = D/n. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter Metric
open scoped Topology

namespace HotSpots.CoreMixed

def sequenceMass (a : (n : ℕ) → Space n → ℝ) (n : ℕ) : ℝ :=
  if hn : 0 < n then exceptionalProbability n hn (ProductGaussian.core_radius_pos hn) (a n) else 0

theorem sequenceMass_nonneg (a : (n : ℕ) → Space n → ℝ) (n : ℕ) : 0 ≤ sequenceMass a n := by
  unfold sequenceMass
  split
  · exact measureReal_nonneg
  · exact le_refl 0

variable {D b : ℝ} (hD : 0 ≤ D) (a : (n : ℕ) → Space n → ℝ)
  (hm : ∀ n, 0 < n → AEMeasurable (a n) (volume.restrict (ball (0 : Space n) (2 * Real.sqrt n))))
  (ha : ∀ n, 0 < n → ∀ y ∈ ball (0 : Space n) (2 * Real.sqrt n), a n y ∈ Icc 2 b)

def sequenceValue (n : ℕ) : ℝ :=
  if hn : 0 < n then
    ballValue IntervalBaseline.length_pos (div_nonneg hD (Nat.cast_nonneg n))
      (a n) (hm n hn) (ha n hn) (ProductGaussian.core_radius_pos hn)
  else 0

theorem sequence_comparison {n : ℕ} (hn : 0 < n) (hp : sequenceMass a n < 1) :
    baselineSequence D n ≤ sequenceValue hD a hm ha n ∧
      sequenceValue hD a hm ha n ≤ baselineSequence D n / (1 - sequenceMass a n) := by
  have hp' : exceptionalProbability n hn (ProductGaussian.core_radius_pos hn) (a n) < 1 := by
    simpa only [sequenceMass, dif_pos hn] using hp
  simpa only [sequenceValue, sequenceMass, dif_pos hn, baselineSequence] using
    ballValue_comparison IntervalBaseline.length_pos (div_nonneg hD (Nat.cast_nonneg n))
      (a n) (hm n hn) (ha n hn) hn (ProductGaussian.core_radius_pos hn) hp'

theorem sequence_asymptotics {C c : ℝ} (hC : 0 < C) (hc : 0 < c)
    (hp : ∀ n, 0 < n → sequenceMass a n ≤ C * Real.exp (-c * n)) :
    (∃ C' : ℝ, 0 < C' ∧ ∀ᶠ n in atTop,
      0 ≤ sequenceValue hD a hm ha n - baselineSequence D n ∧
        sequenceValue hD a hm ha n - baselineSequence D n ≤ C' * Real.exp (-c * n)) ∧
      Tendsto (sequenceValue hD a hm ha) atTop (𝓝 IntervalBaseline.eigenvalue) := by
  have hmass : ∀ᶠ n in atTop, 0 ≤ sequenceMass a n ∧ sequenceMass a n ≤ C * Real.exp (-c * n) := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact ⟨sequenceMass_nonneg a n, hp n hn⟩
  have hcomp : ∀ᶠ n in atTop, sequenceMass a n < 1 →
      baselineSequence D n ≤ sequenceValue hD a hm ha n ∧
        sequenceValue hD a hm ha n ≤ baselineSequence D n / (1 - sequenceMass a n) := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact sequence_comparison hD a hm ha hn
  exact ⟨eigenvalue_exponential_error hD hC hc hmass hcomp,
    eigenvalue_tendsto hD hC hc hmass hcomp⟩

end HotSpots.CoreMixed
