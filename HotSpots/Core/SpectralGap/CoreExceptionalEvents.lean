import HotSpots.Core.Detector.Detector
import HotSpots.Core.Potential.CoreParameter

/-! Failure of the actual hot plateau forces one of three fixed empirical deviations. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set

namespace HotSpots.CoreMass

def deviation (β d : ℝ) : ℝ := min (3 / 4) (min (β / 2) (d / 4))

theorem deviation_pos {β d : ℝ} (hβ : 0 < β) (hd : 0 < d) : 0 < deviation β d := by
  unfold deviation
  positivity

theorem deviation_bounds (β d : ℝ) :
    deviation β d ≤ 3 / 4 ∧ deviation β d ≤ β / 2 ∧ deviation β d ≤ d / 4 := by
  exact ⟨min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
    (min_le_right _ _).trans (min_le_right _ _)⟩

def deviationEvent {n : ℕ} (g : ℝ → ℝ) (m ε : ℝ) : Set (Space n) :=
  {y | ε ≤ |Empirical.average g y - m|}

def exceptional {n : ℕ} (ψ : ℝ → ℝ) (β d b : ℝ) : Set (Space n) :=
  {y | CoreParameter.parameter ψ β d b y ≠ 2}

theorem exceptional_subset {n : ℕ} (ψ : ℝ → ℝ) {β d m : ℝ} (b : ℝ)
    (hβ : 0 < β) (hd : 0 < d) (hm : m ≤ -β) :
    exceptional (n := n) ψ β d b ⊆
      (deviationEvent (fun r : ℝ => r ^ 2) (1 / 2) (deviation β d) ∪
        deviationEvent ψ m (deviation β d)) ∪
        deviationEvent Clipping.excess d (deviation β d) := by
  intro y hy
  by_contra h
  have hq : |Empirical.average (fun r : ℝ => r ^ 2) y - 1 / 2| < deviation β d := by
    by_contra hn
    exact h (Or.inl (Or.inl (le_of_not_gt hn)))
  have hf : |Empirical.average ψ y - m| < deviation β d := by
    by_contra hn
    exact h (Or.inl (Or.inr (le_of_not_gt hn)))
  have hh : |Empirical.average Clipping.excess y - d| < deviation β d := by
    by_contra hn
    exact h (Or.inr (le_of_not_gt hn))
  have hbds := deviation_bounds β d
  have hz : CoreCutoff.theta β d (CoreStatistics.statistics ψ y) = 0 := by
    apply CoreCutoff.zero hβ hd
    · change Empirical.average (fun r : ℝ => r ^ 2) y ≤ 5 / 4
      linarith [(abs_lt.mp hq).2, hbds.1]
    · change Empirical.average ψ y ≤ -β / 2
      linarith [(abs_lt.mp hf).2, hbds.2.1]
    · change 3 * d / 4 ≤ Empirical.average Clipping.excess y
      linarith [(abs_lt.mp hh).1, hbds.2.2]
  exact hy (by simp only [CoreParameter.parameter, hz, mul_zero, add_zero])

end HotSpots.CoreMass
