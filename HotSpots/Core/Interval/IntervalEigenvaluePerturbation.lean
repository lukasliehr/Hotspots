import HotSpots.Core.Interval.IntervalQuadraticWeight
import HotSpots.Core.Interval.IntervalBaselineGround

/-! Eigenvalue convergence and a uniform positive mixed spectral gap for
the actual exponential-quadratic interval forms. -/

noncomputable section
set_option autoImplicit false
open Set Filter
open scoped Topology

namespace HotSpots.IntervalPerturbation

theorem exp_squeeze_tendsto {A α : ℝ} {v : ℝ → ℝ}
    (hb : ∀ ε : ℝ, 0 ≤ ε → Real.exp (-ε * A ^ 2) * α ≤ v ε ∧
      v ε ≤ Real.exp (ε * A ^ 2) * α) :
    Tendsto v (𝓝[≥] 0) (𝓝 α) := by
  have hcl : Continuous (fun ε : ℝ => Real.exp (-ε * A ^ 2) * α) := by fun_prop
  have hcu : Continuous (fun ε : ℝ => Real.exp (ε * A ^ 2) * α) := by fun_prop
  have hl : Tendsto (fun ε : ℝ => Real.exp (-ε * A ^ 2) * α) (𝓝[≥] 0) (𝓝 α) := by
    simpa only [neg_zero, zero_mul, Real.exp_zero, one_mul] using
      (hcl.tendsto 0).mono_left nhdsWithin_le_nhds
  have hu : Tendsto (fun ε : ℝ => Real.exp (ε * A ^ 2) * α) (𝓝[≥] 0) (𝓝 α) := by
    simpa only [zero_mul, Real.exp_zero, one_mul] using
      (hcu.tendsto 0).mono_left nhdsWithin_le_nhds
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (hb ε hε).1
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (hb ε hε).2

theorem mixedValue_tendsto {A : ℝ} (hA : 0 < A) (a : ℝ) (n : ℕ) :
    Tendsto (fun ε => mixedValue hA a ε n) (𝓝[≥] 0) (𝓝 (mixedValue hA a 0 n)) :=
  exp_squeeze_tendsto (fun _ε hε => mixedValue_compare hA a hε n)

theorem neumannValue_tendsto {A : ℝ} (hA : 0 < A) (a : ℝ) (n : ℕ) :
    Tendsto (fun ε => neumannValue hA a ε n) (𝓝[≥] 0) (𝓝 (neumannValue hA a 0 n)) :=
  exp_squeeze_tendsto (fun _ε hε => neumannValue_compare hA a hε n)

theorem uniform_mixed_gap {A : ℝ} (hA : 0 < A) (a : ℝ) :
    ∃ ε₀ L γ : ℝ, 0 < ε₀ ∧ 0 < L ∧ 0 < γ ∧
      ∀ ε ∈ Icc 0 ε₀, mixedValue hA a ε 0 ≤ L ∧
        γ ≤ mixedValue hA a ε 1 - mixedValue hA a ε 0 := by
  let α := mixedValue hA a 0 0
  let β := mixedValue hA a 0 1
  have hα : 0 < α := HotSpots.Interval.mixed_ground_positive hA _
  have hβ : 0 ≤ β := mixedValue_nonneg hA a 0 1
  have hgap : α < β := mixedValue_strictMono hA a 0 (by decide : 0 < 1)
  let G : ℝ → ℝ := fun ε => Real.exp (-ε * A ^ 2) * β - Real.exp (ε * A ^ 2) * α
  have hGc : Continuous G := by dsimp [G]; fun_prop
  have hG0 : 0 < G 0 := by simpa only [G, neg_zero, zero_mul, Real.exp_zero, one_mul] using sub_pos.mpr hgap
  have hev : ∀ᶠ ε in 𝓝[≥] (0 : ℝ), 0 < G ε :=
    ((hGc.tendsto 0).eventually (eventually_gt_nhds hG0)).filter_mono nhdsWithin_le_nhds
  obtain ⟨ε₀, hε₀, hsmall⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp hev
  refine ⟨ε₀, Real.exp (ε₀ * A ^ 2) * α, G ε₀, hε₀,
    mul_pos (Real.exp_pos _) hα, hsmall ⟨hε₀.le, le_rfl⟩, ?_⟩
  intro ε hε
  have hupper : mixedValue hA a ε 0 ≤ Real.exp (ε₀ * A ^ 2) * α :=
    (mixedValue_compare hA a hε.1 0).2.trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right hε.2 (sq_nonneg A))) hα.le)
  have hlower : Real.exp (-ε₀ * A ^ 2) * β ≤ mixedValue hA a ε 1 := by
    apply le_trans _ (mixedValue_compare hA a hε.1 1).1
    apply mul_le_mul_of_nonneg_right _ hβ
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right (neg_le_neg hε.2) (sq_nonneg A)
  exact ⟨hupper, sub_le_sub hlower hupper⟩

theorem baseline_density : density 2 0 = IntervalBaseline.density := by
  funext x
  simp only [density, zero_mul, sub_zero, IntervalBaseline.density, ConstantDrift.weight, mul_one]

theorem baseline_boundedDensity : boundedDensity IntervalBaseline.length_pos 2 0 =
    IntervalBaseline.boundedDensity := by
  unfold boundedDensity IntervalBaseline.boundedDensity
  congr 1
  exact baseline_density

theorem mixed_ground_tendsto : Tendsto
    (fun ε => mixedValue IntervalBaseline.length_pos 2 ε 0) (𝓝[≥] 0) (𝓝 IntervalBaseline.eigenvalue) := by
  have hbase : mixedValue IntervalBaseline.length_pos 2 0 0 = IntervalBaseline.eigenvalue := by
    unfold mixedValue
    rw [baseline_boundedDensity]
    exact IntervalBaseline.mixedValue_eq
  rw [← hbase]
  exact mixedValue_tendsto IntervalBaseline.length_pos 2 0

end HotSpots.IntervalPerturbation
