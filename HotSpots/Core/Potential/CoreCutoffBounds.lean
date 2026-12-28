import HotSpots.Core.Potential.CoreDerivativeSuprema
import HotSpots.Core.Potential.CoreParameterLines

/-! The complete cutoff-derivative contract, using the finite suprema in the written proof. -/

noncomputable section
set_option autoImplicit false
open Set Metric MeasureTheory
open scoped ContDiff NNReal

namespace HotSpots.CoreParameter

def K₁ (ψ : ℝ → ℝ) (β d b : ℝ) : ℝ :=
  firstConstant b (cutoffFirst β d) (detectorFirst ψ)

def K₂ (ψ : ℝ → ℝ) (β d b : ℝ) : ℝ :=
  secondConstant b (cutoffFirst β d) (cutoffSecond β d) (detectorFirst ψ) (detectorSecond ψ)

theorem cutoff_bounds {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (β d : ℝ) {b : ℝ} (hb : 2 ≤ b) (n : ℕ) (hn : 0 < n) :
    (ContDiff ℝ 1 (parameter (n := n) ψ β d b) ∧
      ∀ R : ℝ, 0 ≤ R → ∃ K : ℝ≥0,
        LipschitzOnWith K (fderiv ℝ (parameter (n := n) ψ β d b)) (closedBall 0 R)) ∧
    (∀ y : Space n, parameter ψ β d b y ∈ Icc (2 : ℝ) b) ∧
    (∀ y : Space n, ‖y‖ ≤ 3 * Real.sqrt n →
      ‖gradient (parameter ψ β d b) y‖ ≤ K₁ ψ β d b / Real.sqrt n) ∧
    (∀ᵐ y : Space n ∂volume, DifferentiableAt ℝ (fderiv ℝ (parameter ψ β d b)) y ∧
      (‖y‖ ≤ 3 * Real.sqrt n →
        ‖fderiv ℝ (fderiv ℝ (parameter ψ β d b)) y‖ ≤ K₂ ψ β d b / n)) := by
  obtain ⟨hf, hff, hΘ₁, hΘ₂⟩ := supremum_bounds hψ hc β d
  have hψ₁ : ContDiff ℝ 1 ψ := hψ.of_le (by decide)
  have hψ₂ : ContDiff ℝ 2 ψ := hψ.of_le (by decide)
  exact ⟨c11_on_balls hψ₂ β d b hf hff hn, mem_Icc ψ β d hb,
    fun _ hy => gradient_bound hψ₁ β d hb hΘ₁ hf hn hy,
    ae_second_bound hψ₂ β d hb hΘ₁ hΘ₂ hf hff hn⟩

theorem cutoff_line_bounds {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (β d : ℝ) {b : ℝ} (hb : 2 ≤ b) {n : ℕ} (hn : 0 < n) (y v : Space n) :
    ContDiff ℝ 1 (fun s => parameter ψ β d b (CoreStatistics.line y v s)) ∧
    ∀ t : ℝ, t ∉ CoreStatistics.badTimes y v →
      ContDiffAt ℝ ∞ (fun s => parameter ψ β d b (CoreStatistics.line y v s)) t ∧
      (‖CoreStatistics.line y v t‖ ≤ 3 * Real.sqrt n →
        |deriv (fun s => parameter ψ β d b (CoreStatistics.line y v s)) t| ≤
          K₁ ψ β d b / Real.sqrt n * ‖v‖ ∧
        DifferentiableAt ℝ (deriv (fun s => parameter ψ β d b (CoreStatistics.line y v s))) t ∧
        |deriv (deriv (fun s => parameter ψ β d b (CoreStatistics.line y v s))) t| ≤
          K₂ ψ β d b / n * ‖v‖ ^ 2) := by
  obtain ⟨hf, hff, hΘ₁, hΘ₂⟩ := supremum_bounds hψ hc β d
  have hψ₁ : ContDiff ℝ 1 ψ := hψ.of_le (by decide)
  refine ⟨(contDiff hψ₁ β d b).comp ((CoreStatistics.line_contDiff y v).of_le (by decide)), ?_⟩
  intro t ht
  refine ⟨line_contDiffAt hψ β d b ht, ?_⟩
  intro hy
  exact ⟨line_first_bound hψ₁ β d hb hΘ₁ hf hn hy,
    line_second_bound hψ β d hb hΘ₁ hΘ₂ hf hff hn ht hy⟩

end HotSpots.CoreParameter
