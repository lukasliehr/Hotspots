import HotSpots.Core.TransverseHeat.CoreTransverseGeometry
import HotSpots.Core.TransverseHeat.BallTransverseDomination

/-! The cold core bound gives the terminal and radial transverse heat estimates. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open MeasureTheory Set Filter Metric
open scoped NNReal
namespace HotSpots.CoreTransverse
open Cylinder WeightedSobolev CoreCold OrdinaryBallHeat
variable {ψ : ℝ → ℝ} {D b c d : ℝ} (hD : 0 ≤ D) (hψ : ContDiff ℝ 1 ψ)
  (hb : 2 ≤ b) (β : ℝ) {n : ℕ} (hn : 0 < n) (u : NormalizedCore hD hψ hb β hn)
  (hcold : ∀ x ∈ Icc (0 : ℝ) 4, ∀ y ∈ closedBall (0 : Space n) (2 * Real.sqrt n),
    cold ψ c d y → u.value (point n (x, y)) < 1 / 10)

local instance cold_heat_compact (k : ℕ) (R : ℝ) : CompactSpace (closure (ball (0 : Space k) R)) :=
  isCompact_iff_compactSpace.mp isBounded_ball.isCompact_closure
local instance cold_heat_finite (k : ℕ) (R : ℝ) : IsFiniteMeasure (volume.restrict (ball (0 : Space k) R)) :=
  ⟨by simpa using isBounded_ball.measure_lt_top (μ := (volume : Measure (Space k)))⟩

include hcold

theorem clipped_face_cold {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (y : closure (GaussianBall.ouDomain n)) (hy : cold ψ c d (Clipping.vector a y.val)) :
    Clipping.onClosure hn (face hD hψ hb β hn u) ha y < 1 / 10 := by
  apply hcold 4 (by norm_num) _ _ hy
  exact Clipping.preserves_closedBall ha ((closure_ball 0 (GaussianBall.radius_pos hn).ne').subset y.2)

theorem clipped_face_terminal {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hd : 4 * a ^ 2 < d / 3) :
    ∀ y, Clipping.onClosure hn (face hD hψ hb β hn u) ha y ≤ 1 / 10 := by
  intro y
  exact (clipped_face_cold hD hψ hb β hn u hcold ha y
    (terminal_cold hn ψ c ha hd ((closure_ball 0 (GaussianBall.radius_pos hn).ne').subset y.2))).le

theorem clipped_face_heat_large {a : ℝ} (ha : a ∈ Icc (3 / 4 : ℝ) 1)
    (t : ℝ≥0) (x : closure (GaussianBall.ouDomain n)) (hx : ‖x.val‖ = 2 * Real.sqrt n) :
    heat hn (GaussianBall.radius_pos hn) t
      (Clipping.onClosure hn (face hD hψ hb β hn u) ⟨by linarith [ha.1], ha.2⟩) x ≤
        1 / 10 + 18 / (n : ℝ) := by
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have ha01 : a ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ha.1], ha.2⟩
  have hpoint : ∀ y : closure (GaussianBall.ouDomain n),
      Clipping.onClosure hn (face hD hψ hb β hn u) ha01 y ≤
        1 / 10 + (9 / (4 * (n : ℝ))) * ((2 * Real.sqrt n) ^ 2 - ‖y.val‖ ^ 2) := by
    intro y
    have hsq : (2 * Real.sqrt (n : ℝ)) ^ 2 = 4 * n := OrdinaryBallHeat.gaussianBall_radius_squared n
    have hy := (closure_ball 0 (GaussianBall.radius_pos hn).ne').subset y.2
    have hd0 : 0 ≤ (2 * Real.sqrt (n : ℝ)) ^ 2 - ‖y.val‖ ^ 2 := by rw [hsq]; exact sub_nonneg.mpr (ball_norm_sq_le hn hy)
    rcases clipped_cold_or_deficit hn ψ c d ha y.val with hc | hr
    · exact (clipped_face_cold hD hψ hb β hn u hcold ha01 y hc).le.trans (le_add_of_nonneg_right (mul_nonneg (by positivity) hd0))
    · have hq := (face_bounds hD hψ hb β hn u (Clipping.closureMap hn ha01 y)).2
      have hh := mul_le_mul_of_nonneg_left hr (show 0 ≤ 9 / (4 * (n : ℝ)) by positivity)
      have he : 9 / (4 * (n : ℝ)) * (4 * (n : ℝ) / 9) = 1 := by field_simp
      rw [he] at hh
      exact hq.trans (by rw [hsq]; linarith only [hh])
  have hh := radial_deficit_domination hn (GaussianBall.radius_pos hn) (gaussianBall_radius_squared n)
    (Clipping.onClosure hn (face hD hψ hb β hn u) ha01) (by positivity) hpoint t x hx
  convert hh using 1 <;> ring

theorem maximum_heat_bound {L : ℝ≥0}
    (hL : LipschitzOnWith L u.value (closure (domain 4 (GaussianBall.ouDomain n))))
    (t : ℝ≥0) (x : closure (GaussianBall.ouDomain n)) (hx : ‖x.val‖ = 2 * Real.sqrt n) :
    heat hn (GaussianBall.radius_pos hn) t (maximum hD hψ hb β hn u hL) x ≤ 1 / 10 + 4 / (n : ℝ) := by
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hpoint : ∀ y : closure (GaussianBall.ouDomain n),
      maximum hD hψ hb β hn u hL y ≤ 1 / 10 + (1 / (2 * (n : ℝ))) * ((2 * Real.sqrt n) ^ 2 - ‖y.val‖ ^ 2) := by
    intro y
    have hsq : (2 * Real.sqrt (n : ℝ)) ^ 2 = 4 * n := gaussianBall_radius_squared n
    have hy := (closure_ball 0 (GaussianBall.radius_pos hn).ne').subset y.2
    have hd0 : 0 ≤ (2 * Real.sqrt (n : ℝ)) ^ 2 - ‖y.val‖ ^ 2 := by rw [hsq]; exact sub_nonneg.mpr (ball_norm_sq_le hn hy)
    rcases cold_or_deficit hn ψ c d y.val with hc | hr
    · exact (maximum_cold hD hψ hb β hn u hcold y.2 hc).le.trans (le_add_of_nonneg_right (mul_nonneg (by positivity) hd0))
    · have hq := (maximum_bounds hD hψ hb β hn u y.2).2
      have hh := mul_le_mul_of_nonneg_left hr (show 0 ≤ 1 / (2 * (n : ℝ)) by positivity)
      have he : 1 / (2 * (n : ℝ)) * (2 * (n : ℝ)) = 1 := by field_simp
      rw [he, ← hsq] at hh
      exact hq.trans (by linarith only [hh])
  have hh := radial_deficit_domination hn (GaussianBall.radius_pos hn) (gaussianBall_radius_squared n)
    (maximum hD hψ hb β hn u hL) (by positivity) hpoint t x hx
  convert hh using 1 <;> ring

end HotSpots.CoreTransverse
