import HotSpots.Foundations.ConditionalSmoothTests

/-! The finite conditional-kernel proof unit. The imported results give
the covariance gradient formula and a.e. Hessian formula for actual C1,1
parameters. This file records the uniform normalization bounds and the
dimension limit with constants fixed in advance. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology

namespace HotSpots.ConditionalKernel

theorem partition_bounds_on {n : ℕ} {A ε b : ℝ} (hA : 0 < A) (hε : 0 ≤ ε)
    {B : Set (Space n)} {a : Space n → ℝ} (ha : ∀ y ∈ B, a y ∈ Icc 2 b) :
    ∀ y ∈ B, 0 < partition A ε (a y) ∧
      A * Real.exp (-b * A - ε * A ^ 2) ≤ partition A ε (a y) ∧ partition A ε (a y) ≤ A := by
  intro y hy
  have ha0 : 0 ≤ a y := (by norm_num : (0 : ℝ) ≤ 2).trans (ha y hy).1
  exact ⟨partition_pos hA ε (a y), partition_lower hA ha0 (ha y hy).2 hε,
    partition_upper hA ha0 hε⟩

theorem conditional_coordinate_bounds {A : ℝ} (hA : 0 < A) (ε a : ℝ) :
    (0 ≤ average A ε a (fun x => x) ∧ average A ε a (fun x => x) ≤ A) ∧
      (0 ≤ average A ε a (fun x => (x - average A ε a (fun t => t)) ^ 2) ∧
        average A ε a (fun x => (x - average A ε a (fun t => t)) ^ 2) ≤ A ^ 2) := by
  rw [average_id, ← variance_eq_average_centered hA]
  exact ⟨⟨mean_nonneg hA ε a, mean_le hA ε a⟩, ⟨variance_nonneg hA ε a, variance_le hA ε a⟩⟩

theorem hessian_coefficient_tendsto (A K₁ K₂ : ℝ) :
    Tendsto (fun n : ℕ => 2 - (A * K₂ + A ^ 2 * K₁ ^ 2) / (n : ℝ)) atTop (𝓝 2) := by
  simpa only [sub_zero] using
    (tendsto_const_nhds (x := (2 : ℝ))).sub
      (tendsto_const_div_atTop_nhds_zero_nat (A * K₂ + A ^ 2 * K₁ ^ 2))

end HotSpots.ConditionalKernel
