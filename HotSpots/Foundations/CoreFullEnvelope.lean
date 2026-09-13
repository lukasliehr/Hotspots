import HotSpots.Foundations.CoreCommonEnvelope
import HotSpots.Foundations.WingProfileEnvelope
import HotSpots.Foundations.WingProfileUniqueness

/-! The positive-half fiber maximum dominates the full odd core. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric
namespace HotSpots.CoreCold
open Cylinder WeakTransport

theorem full_core_fiber_bound {n : ℕ} (hn : 0 < n) {f : Space (n + 1) → ℝ}
    (hf : ContinuousOn f (closure (domain 4 (ball (0 : Space n) (2 * Real.sqrt n)))))
    (hodd : ∀ z ∈ closure (CorePotential.core n), f (reflection n z) = -f z)
    {a : ℝ} (ha : a ∈ Icc (-4 : ℝ) 4) {y : Space n}
    (hy : y ∈ closedBall (0 : Space n) (2 * Real.sqrt n)) :
    |f (point n (a, y))| ≤ fiberSup 4 f y := by
  have hy' : y ∈ closure (ball (0 : Space n) (2 * Real.sqrt n)) := by
    rwa [closure_ball (0 : Space n) (ProductGaussian.core_radius_pos hn).ne']
  by_cases hap : 0 ≤ a
  · exact le_fiberSup IntervalBaseline.length_pos hf hy' ⟨hap, ha.2⟩
  · have h := hodd (point n (a, y)) (Wing.core_point_mem_closure hn ha hy)
    rw [reflection_point] at h
    have hh := le_fiberSup IntervalBaseline.length_pos hf hy' (show -a ∈ Icc (0 : ℝ) 4 by
      constructor <;> linarith [ha.1])
    rwa [h, abs_neg] at hh

end HotSpots.CoreCold
