import HotSpots.Core.SpectralGap.CoreMixedQuadraticFubini
import HotSpots.Core.SpectralGap.GaussianBallIntegration

/-! Exact mass of the baseline-drift plateau under the actual Gaussian ball law. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter Metric

namespace HotSpots.CoreMixed

def plateau {n : ℕ} (a : Space n → ℝ) : Set (Space n) := {y | a y = 2}

def exceptionalProbability (n : ℕ) (hn : 0 < n) {R : ℝ} (hR : 0 < R) (a : Space n → ℝ) : ℝ :=
  (GaussianBall.probability n hn hR).real {y | a y ≠ 2}

theorem plateau_nullMeasurable {n : ℕ} {B : Set (Space n)} {a : Space n → ℝ}
    (hm : AEMeasurable a (volume.restrict B)) : NullMeasurableSet (plateau a) (volume.restrict B) :=
  hm.nullMeasurableSet_preimage (measurableSet_singleton 2)

theorem gaussianFactor_integrable {n : ℕ} {B : Set (Space n)} (hb : Bornology.IsBounded B) :
    IntegrableOn (ConditionalKernel.gaussianFactor (n := n)) B := by
  let : IsFiniteMeasure (volume.restrict B) := ⟨by simpa using hb.measure_lt_top (μ := volume)⟩
  have h : MemLp (ConditionalKernel.gaussianFactor (n := n)) 1 (volume.restrict B) :=
    MemLp.of_bound (ConditionalKernel.gaussianFactor_continuous n).aestronglyMeasurable 1
      (Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs, abs_of_pos (ConditionalKernel.gaussianFactor_pos y)]
        exact ConditionalKernel.gaussianFactor_le_one y)
  exact h.integrable (by norm_num)

theorem plateau_integrable {n : ℕ} {B : Set (Space n)} (hb : Bornology.IsBounded B)
    {a : Space n → ℝ} (hm : AEMeasurable a (volume.restrict B)) :
    IntegrableOn ((plateau a).indicator ConditionalKernel.gaussianFactor) B :=
  (gaussianFactor_integrable hb).indicator₀ (plateau_nullMeasurable hm)

theorem plateau_probability {n : ℕ} (hn : 0 < n) {R : ℝ} (hR : 0 < R)
    {a : Space n → ℝ} (hm : AEMeasurable a (volume.restrict (ball (0 : Space n) R))) :
    (∫ y, (plateau a).indicator (fun _ => (1 : ℝ)) y ∂GaussianBall.probability n hn hR) =
      1 - exceptionalProbability n hn hR a := by
  have hp : NullMeasurableSet (plateau a) (GaussianBall.probability n hn hR) :=
    (hm.mono_ac (GaussianBall.probability_absolutelyContinuous n hn hR)).nullMeasurableSet_preimage
      (measurableSet_singleton 2)
  have he := measureReal_compl₀ hp
  have hi : (∫ y, (plateau a).indicator (fun _ => (1 : ℝ)) y ∂GaussianBall.probability n hn hR) =
      (GaussianBall.probability n hn hR).real (plateau a) := by
    rw [integral_indicator₀ hp]
    simp [measureReal_def]
  rw [hi]
  have he' : exceptionalProbability n hn hR a =
      1 - (GaussianBall.probability n hn hR).real (plateau a) := by
    simpa only [exceptionalProbability, plateau, compl_ofPred, measureReal_def,
      measure_univ, ENNReal.toReal_one] using he
  linarith

theorem plateau_mass {n : ℕ} (hn : 0 < n) {R : ℝ} (hR : 0 < R)
    {a : Space n → ℝ} (hm : AEMeasurable a (volume.restrict (ball (0 : Space n) R))) :
    (∫ y in ball (0 : Space n) R, (plateau a).indicator ConditionalKernel.gaussianFactor y) =
      GaussianBall.normalization n R * (1 - exceptionalProbability n hn hR a) := by
  have hi := plateau_probability hn hR hm
  rw [GaussianBall.probability_integral] at hi
  have he : (fun y => GaussianBall.density n y • (plateau a).indicator (fun _ => (1 : ℝ)) y) =
      (plateau a).indicator ConditionalKernel.gaussianFactor := by
    funext y
    by_cases hy : y ∈ plateau a <;>
      simp [hy, GaussianBall.density, ConditionalKernel.gaussianFactor]
  rw [he, smul_eq_mul] at hi
  calc
    _ = GaussianBall.normalization n R * ((GaussianBall.normalization n R)⁻¹ *
        ∫ y in ball (0 : Space n) R, (plateau a).indicator ConditionalKernel.gaussianFactor y) := by
      rw [← mul_assoc, mul_inv_cancel₀ (GaussianBall.normalization_pos hn hR).ne', one_mul]
    _ = _ := congrArg (fun r => GaussianBall.normalization n R * r) hi

end HotSpots.CoreMixed
