import HotSpots.Foundations.CoreColdPotentialBounds
import HotSpots.Foundations.CoreCutoffBounds

/-! The eventual half-core moment constant is independent of the selected drift. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
open Set Metric Filter
open scoped NNReal Topology ContDiff
namespace HotSpots.CoreCold
open CoreParameter Cylinder

theorem K₁_nonnegative (ψ : ℝ → ℝ) (β d : ℝ) {b : ℝ} (hb : 2 ≤ b) : 0 ≤ K₁ ψ β d b := by
  unfold K₁ firstConstant
  positivity

theorem parameter_lipschitz {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (β d : ℝ) {b : ℝ} (hb : 2 ≤ b) {n : ℕ} (hn : 0 < n) :
    LipschitzOnWith ⟨K₁ ψ β d b / Real.sqrt n,
      div_nonneg (K₁_nonnegative ψ β d hb) (Real.sqrt_nonneg _)⟩
      (parameter (n := n) ψ β d b) (closedBall 0 (2 * Real.sqrt n)) := by
  have hψ₁ : ContDiff ℝ 1 ψ := hψ.of_le (by simp)
  apply Convex.lipschitzOnWith_of_nnnorm_fderiv_le
    (fun y _ => (contDiff hψ₁ β d b).differentiable one_ne_zero y) _ (convex_closedBall 0 _)
  intro y hy
  obtain ⟨hf, _, hΘ, _⟩ := supremum_bounds hψ hc β d
  have hy' : ‖y‖ ≤ 3 * Real.sqrt n := by
    have hh := mem_closedBall_zero_iff.mp hy
    linarith [Real.sqrt_nonneg (n : ℝ)]
  exact_mod_cast fderiv_bound hψ₁ β d hb hΘ hf hn hy'

theorem eventual_small_drift {D K b : ℝ} (hD : 0 ≤ D) (hK : 0 ≤ K) :
    ∀ᶠ n : ℕ in atTop, 0 < n ∧
      b + 4 * (K / Real.sqrt n) + 2 * (D / n) * 4 ≤ Real.sqrt n := by
  have ht : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop (0 : ℕ), ht.eventually (eventually_ge_atTop (b + 4 * K + 8 * D))]
    with n hn hbig
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hs : (1 : ℝ) ≤ Real.sqrt n := by
    nlinarith [Real.sqrt_nonneg (n : ℝ), Real.sq_sqrt (Nat.cast_nonneg n)]
  have hk : K / Real.sqrt n ≤ K := div_le_self hK hs
  have hd : D / n ≤ D := div_le_self hD hnR
  exact ⟨hn, by linarith⟩

theorem eventual_halfPotential_lipschitz {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hc : HasCompactSupport ψ) (β d : ℝ) {b D : ℝ} (hb : 2 ≤ b) (hD : 0 ≤ D) :
    ∀ᶠ n : ℕ in atTop, 0 < n ∧
      LipschitzOnWith ⟨5 * Real.sqrt n, by positivity⟩
        (halfPotential (n := n) (D / n) (parameter (n := n) ψ β d b))
        (domain 4 (ball (0 : Space n) (2 * Real.sqrt n))) := by
  filter_upwards [eventual_small_drift (b := b) hD (K₁_nonnegative ψ β d hb)] with n hn
  refine ⟨hn.1, ?_⟩
  have hh := halfPotential_lipschitz (by norm_num : (0 : ℝ) ≤ 4)
    (by positivity : 0 ≤ 2 * Real.sqrt n) (by linarith : 0 ≤ b)
    (div_nonneg hD (Nat.cast_nonneg n))
    (fun y (_hy : y ∈ closedBall (0 : Space n) (2 * Real.sqrt n)) =>
      ⟨(by norm_num : (0 : ℝ) ≤ 2).trans (mem_Icc ψ β d hb y).1, (mem_Icc ψ β d hb y).2⟩)
    (parameter_lipschitz hψ hc β d hb hn.1)
  apply hh.weaken
  change b + 4 * (K₁ ψ β d b / Real.sqrt n) + 2 * (D / n) * 4 +
    2 * (2 * Real.sqrt n) ≤ 5 * Real.sqrt n
  linarith [hn.2]

theorem halfCore_diameter_scaled {n : ℕ} (hn : 0 < n)
    {z w : Space (n + 1)} (hz : z ∈ domain 4 (ball 0 (2 * Real.sqrt n)))
    (hw : w ∈ domain 4 (ball 0 (2 * Real.sqrt n))) : ‖z - w‖ ≤ 8 * Real.sqrt n := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hs : (1 : ℝ) ≤ Real.sqrt n := by
    nlinarith [Real.sqrt_nonneg (n : ℝ), Real.sq_sqrt (Nat.cast_nonneg n)]
  exact (halfCore_diameter (by norm_num) (by positivity) hz hw).trans (by linarith)

theorem quadratic_moment_coefficient {n : ℕ} (hn : 0 < n) {c : ℝ} (hc : 0 ≤ c) :
    c / n * (2 * (n + 1 : ℕ) + 2 * (5 * Real.sqrt n) * (8 * Real.sqrt n)) ≤ 84 * c := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have he : (2 * (n + 1 : ℕ) + 2 * (5 * Real.sqrt n) * (8 * Real.sqrt n) : ℝ) = 82 * n + 2 := by
    push_cast
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg n)]
  rw [he, div_mul_eq_mul_div, div_le_iff₀ (by linarith : (0 : ℝ) < n)]
  nlinarith [mul_le_mul_of_nonneg_left hnR hc]

end HotSpots.CoreCold
