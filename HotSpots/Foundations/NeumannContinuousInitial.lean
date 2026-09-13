import HotSpots.Foundations.NeumannContinuousHeat
import HotSpots.Foundations.NeumannQuadraticMoment

/-! The actual quadratic moment and positivity give a uniform modulus at
time zero for every continuous function on the closure. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Metric
open scoped Topology NNReal ENNReal

namespace HotSpots.WeightedSobolev
variable {d : ℕ} {D : Set (Space d)} (W : Weight D) (hd : 0 < d)
  (ho : IsOpen D) (hb : Bornology.IsBounded D) (hc : Convex ℝ D) (hn : D.Nonempty)
  {U : Space d → ℝ} {L : ℝ≥0} (hL : LipschitzOnWith L U D) (hUc : ConvexOn ℝ D U)
  (hw : ∀ᵐ x ∂volume.restrict D, (W.density x : ℝ) = Real.exp (-U x))
variable [CompactSpace (closure D)] [IsFiniteMeasure (volume.restrict D)]
local notation "T" => continuousNeumannHeat W hd ho hb hc hn hL hUc hw

def closureQuadratic (a : Space d) : C(closure D, ℝ) :=
  closureOfRepresentative (ClassicalPDE.radiusSquare a) (ClassicalPDE.radiusSquare_smooth a).continuous.continuousOn

theorem closureQuadratic_input (a : Space d) :
    closureInput W ho hb (closureQuadratic a) = scalarMap W (quadraticGraph W ho hb a) :=
  closureOfRepresentative_input W ho hb (ClassicalPDE.radiusSquare_smooth a).continuous.continuousOn _
    (quadraticGraph_scalar W ho hb a)

theorem continuousNeumannHeat_quadratic_at (a : closure D) (t : ℝ≥0) :
    T t (closureQuadratic (a : Space d)) a ≤
      (2 * (d : ℝ) + 2 * (L : ℝ) * Metric.diam D) * (t : ℝ) := by
  have hdiam : ∀ x ∈ D, ∀ y ∈ D, ‖x - y‖ ≤ Metric.diam D := fun x hx y hy => by
    simpa only [dist_eq_norm] using Metric.dist_le_diam_of_mem hb hx hy
  have he : neumannHeat W hd ho hb hc hn t (scalarMap W (quadraticGraph W ho hb (a : Space d))) =ᵐ[W.measure]
      closureExtend (T t (closureQuadratic (a : Space d))) := by
    rw [← closureQuadratic_input W ho hb]
    rw [← continuousNeumannHeat_input W hd ho hb hc hn hL hUc hw]
    exact closureInput_ae W ho hb _
  have h := neumann_quadratic_moment_continuous W ho hb hc hn hL hw hdiam hd a.property t
    (closureExtend_continuousOn _) he a a.property
  simpa only [closureExtend_apply _ a.property, sub_self, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_add] using h.2

theorem continuous_quadratic_modulus (f : C(closure D, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ x y : closure D,
      |f y - f x| ≤ ε + A * ‖(y : Space d) - (x : Space d)‖ ^ 2 := by
  obtain ⟨r, hr, hmod⟩ := f.uniform_continuity ε hε
  let A := 2 * ‖f‖ / r ^ 2
  refine ⟨A, by positivity, ?_⟩
  intro x y
  by_cases hxy : dist y x < r
  · have hnear : |f y - f x| < ε := by simpa only [Real.dist_eq] using hmod hxy
    exact hnear.le.trans (le_add_of_nonneg_right (mul_nonneg (by positivity) (sq_nonneg _)))
  · have hrxy : r ^ 2 ≤ ‖(y : Space d) - (x : Space d)‖ ^ 2 := by
      have hdist : r ≤ ‖(y : Space d) - (x : Space d)‖ := by
        simpa only [Subtype.dist_eq, dist_eq_norm] using le_of_not_gt hxy
      exact pow_le_pow_left₀ hr.le hdist 2
    have hdist : |f y - f x| ≤ 2 * ‖f‖ := by
      simpa only [Real.dist_eq] using f.dist_le_two_norm y x
    have hmul := mul_le_mul_of_nonneg_left hrxy (by positivity : 0 ≤ A)
    have hAr : A * r ^ 2 = 2 * ‖f‖ := by dsimp [A]; field_simp
    rw [hAr] at hmul
    exact hdist.trans (hmul.trans (le_add_of_nonneg_left hε.le))

theorem continuousNeumannHeat_initial_modulus (f : C(closure D, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ≥0, ‖T t f - f‖ ≤ ε + B * (t : ℝ) := by
  obtain ⟨A, hA, hmod⟩ := continuous_quadratic_modulus f hε
  let C := 2 * (d : ℝ) + 2 * (L : ℝ) * Metric.diam D
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨A * C, mul_nonneg hA hC, ?_⟩
  intro t
  apply (ContinuousMap.norm_le _ (by positivity : 0 ≤ ε + (A * C) * (t : ℝ))).mpr
  intro x
  have hupper : ∀ y : closure D, f y ≤
      (ContinuousMap.const (closure D) (f x + ε) + A • closureQuadratic (x : Space d) : C(closure D, ℝ)) y := by
    intro y
    have hh := (abs_le.mp (hmod x y)).2
    change f y ≤ f x + ε + A * ‖(y : Space d) - (x : Space d)‖ ^ 2
    linarith
  have hlower : ∀ y : closure D,
      (ContinuousMap.const (closure D) (f x - ε) - A • closureQuadratic (x : Space d) : C(closure D, ℝ)) y ≤ f y := by
    intro y
    have hh := (abs_le.mp (hmod x y)).1
    change f x - ε - A * ‖(y : Space d) - (x : Space d)‖ ^ 2 ≤ f y
    linarith
  have hu := continuousNeumannHeat_order W hd ho hb hc hn hL hUc hw t _ _ hupper x
  have hl := continuousNeumannHeat_order W hd ho hb hc hn hL hUc hw t _ _ hlower x
  rw [map_add, map_smul, continuousNeumannHeat_const] at hu
  rw [map_sub, map_smul, continuousNeumannHeat_const] at hl
  change T t f x ≤ f x + ε + A * T t (closureQuadratic (x : Space d)) x at hu
  change f x - ε - A * T t (closureQuadratic (x : Space d)) x ≤ T t f x at hl
  have hq := mul_le_mul_of_nonneg_left
    (continuousNeumannHeat_quadratic_at W hd ho hb hc hn hL hUc hw x t) hA
  change A * T t (closureQuadratic (x : Space d)) x ≤ A * (C * (t : ℝ)) at hq
  change ‖T t f x - f x‖ ≤ ε + (A * C) * (t : ℝ)
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> nlinarith

theorem continuousNeumannHeat_tendsto_zero (f : C(closure D, ℝ)) :
    Tendsto (fun t : ℝ≥0 => T t f) (𝓝 0) (𝓝 f) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨B, hB, hbound⟩ := continuousNeumannHeat_initial_modulus W hd ho hb hc hn hL hUc hw f (half_pos hε)
  have ht : Tendsto (fun t : ℝ≥0 => B * (t : ℝ)) (𝓝 0) (𝓝 (0 : ℝ)) := by
    simpa using (NNReal.continuous_coe.tendsto (0 : ℝ≥0)).const_mul B
  filter_upwards [ht.eventually (gt_mem_nhds (half_pos hε))] with t ht
  rw [dist_eq_norm]
  exact (hbound t).trans_lt (by linarith)

end HotSpots.WeightedSobolev
