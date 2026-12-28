import HotSpots.Core.SpectralGap.CoreMixedRayleighBounds
import HotSpots.Core.SpectralGap.CoreMixedLowerBound

/-! Both eigenvalue comparisons for the actual measurable-drift mixed form on a ball. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter Metric

namespace HotSpots.CoreMixed

open Cylinder WeightedSobolev

theorem mixed_ground_le_baseline_div {n : ℕ} {A ε R : ℝ} (hA : 0 < A) (hn : 0 < n) (hR : 0 < R)
    (W : Weight (domain A (ball (0 : Space n) R))) {a : Space n → ℝ}
    (hm : AEMeasurable a (volume.restrict (ball (0 : Space n) R)))
    (ha : ∀ y ∈ ball (0 : Space n) R, 2 ≤ a y)
    (hw : (fun z => (W.density z : ℝ)) =ᵐ[volume.restrict (domain A (ball (0 : Space n) R))]
      ConditionalKernel.jointDensity ε a) (hp : exceptionalProbability n hn hR a < 1) :
    mixedValue hA isOpen_ball isBounded_ball (convex_ball _ _) (nonempty_ball.mpr hR) W 0 ≤
      baseline hA ε / (1 - exceptionalProbability n hn hR a) := by
  have h := mixed_ground_mass_comparison isOpen_ball isBounded_ball W hw hA
    (convex_ball _ _) (nonempty_ball.mpr hR) hm ha
  have hmass : (∫ y in ball (0 : Space n) R, ConditionalKernel.gaussianFactor y) =
      GaussianBall.normalization n R := (GaussianBall.normalization_eq_integral n hn hR).symm
  rw [plateau_mass hn hR hm, hmass] at h
  apply (le_div_iff₀ (sub_pos.mpr hp)).mpr
  have hc : GaussianBall.normalization n R *
      (mixedValue hA isOpen_ball isBounded_ball (convex_ball _ _) (nonempty_ball.mpr hR) W 0 *
        (1 - exceptionalProbability n hn hR a)) ≤
      GaussianBall.normalization n R * baseline hA ε := by
    calc
      _ = mixedValue hA isOpen_ball isBounded_ball (convex_ball _ _) (nonempty_ball.mpr hR) W 0 *
          (GaussianBall.normalization n R * (1 - exceptionalProbability n hn hR a)) := by ring
      _ ≤ _ := h
  exact (mul_le_mul_iff_right₀ (GaussianBall.normalization_pos hn hR)).mp hc

variable {n : ℕ} {A ε b R : ℝ} (hA : 0 < A) (hε : 0 ≤ ε)
  (a : Space n → ℝ) (hm : AEMeasurable a (volume.restrict (ball (0 : Space n) R)))
  (ha : ∀ y ∈ ball (0 : Space n) R, a y ∈ Icc 2 b)

def ballWeight : Weight (domain A (ball (0 : Space n) R)) :=
  ConditionalKernel.measurableJointWeight hA hε isOpen_ball a hm ha
    (fun y hy => (show ‖y‖ < R by simpa only [mem_ball, dist_zero_right] using hy).le)

theorem ballWeight_density : (fun z => ((ballWeight hA hε a hm ha).density z : ℝ)) =ᵐ[
    volume.restrict (domain A (ball (0 : Space n) R))] ConditionalKernel.jointDensity ε a :=
  ConditionalKernel.measurableJointWeight_density hA hε isOpen_ball a hm ha _

def ballValue (hR : 0 < R) : ℝ :=
  mixedValue hA isOpen_ball isBounded_ball (convex_ball _ _) (nonempty_ball.mpr hR)
    (ballWeight hA hε a hm ha) 0

theorem ballValue_comparison (hn : 0 < n) (hR : 0 < R)
    (hp : exceptionalProbability n hn hR a < 1) :
    baseline hA ε ≤ ballValue hA hε a hm ha hR ∧
      ballValue hA hε a hm ha hR ≤ baseline hA ε / (1 - exceptionalProbability n hn hR a) := by
  constructor
  · exact mixed_ground_ge_baseline hA isOpen_ball isBounded_ball (convex_ball _ _)
      (nonempty_ball.mpr hR) (ballWeight hA hε a hm ha) hm ha (ballWeight_density hA hε a hm ha)
  · exact mixed_ground_le_baseline_div hA hn hR (ballWeight hA hε a hm ha) hm
      (fun y hy => (ha y hy).1) (ballWeight_density hA hε a hm ha) hp

end HotSpots.CoreMixed
