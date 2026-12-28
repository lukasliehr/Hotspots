import HotSpots.Heat.Approximation.HilbertRationalDensity

/-! Sequential weak compactness through Riesz and a fixed weak-star dual ball,
with the norm lower bound and weak-plus-norm convergence. -/

noncomputable section
set_option autoImplicit false
open Set Filter Metric
open scoped Topology

namespace HotSpots.HilbertWeak

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

def WeakConverges (z : ℕ → H) (u : H) : Prop :=
  ∀ y : H, Tendsto (fun j => inner ℝ (z j) y) atTop (𝓝 (inner ℝ u y))

theorem exists_weak_subsequence [Countable ι] (b : HilbertBasis ι ℝ H)
    (z : ℕ → H) {C : ℝ} (hC : ∀ j, ‖z j‖ ≤ C) :
    ∃ u : H, ∃ ns : ℕ → ℕ, StrictMono ns ∧ WeakConverges (fun j => z (ns j)) u := by
  letI : TopologicalSpace.SeparableSpace H := separable_of_basis b
  let q : ℕ → WeakDual ℝ H := fun j => StrongDual.toWeakDual (InnerProductSpace.toDual ℝ H (z j))
  have hb (j : ℕ) : q j ∈ WeakDual.toStrongDual ⁻¹' closedBall (0 : StrongDual ℝ H) C := by
    simpa [q, mem_closedBall, dist_eq_norm] using hC j
  obtain ⟨p, hp, ns, hns, hlim⟩ := (WeakDual.isSeqCompact_closedBall ℝ H (0 : StrongDual ℝ H) C) hb
  let u : H := (InnerProductSpace.toDual ℝ H).symm (WeakDual.toStrongDual p)
  refine ⟨u, ns, hns, ?_⟩
  intro y
  have hy := (tendsto_iff_forall_eval_tendsto_topDualPairing.mp hlim) y
  change Tendsto (fun j => inner ℝ (z (ns j)) y) atTop (𝓝 (p y)) at hy
  simpa only [u, InnerProductSpace.toDual_symm_apply, WeakDual.toStrongDual_apply] using hy

theorem weak_norm_bounded {z : ℕ → H} {u : H} (h : WeakConverges z u) :
    ∃ C : ℝ, ∀ j, ‖z j‖ ≤ C := by
  obtain ⟨C, hC⟩ := banach_steinhaus (g := fun j => InnerProductSpace.toDual ℝ H (z j)) (by
    intro y
    obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto _ (h y)).exists_norm_le
    exact ⟨C, fun j => hC _ (mem_range_self j)⟩)
  exact ⟨C, fun j => by simpa only [LinearIsometryEquiv.norm_map] using hC j⟩

theorem norm_le_liminf {z : ℕ → H} {u : H} (h : WeakConverges z u) :
    ‖u‖ ≤ liminf (fun j => ‖z j‖) atTop := by
  obtain ⟨C, hC⟩ := weak_norm_bounded h
  have hb : atTop.IsBoundedUnder (· ≤ ·) (fun j => ‖z j‖) := by
    refine ⟨C, ?_⟩
    change ∀ᶠ j in atTop, ‖z j‖ ≤ C
    exact Eventually.of_forall hC
  have hlo : atTop.IsBoundedUnder (· ≥ ·) (fun j => ‖z j‖) := by
    refine ⟨0, ?_⟩
    change ∀ᶠ j in atTop, 0 ≤ ‖z j‖
    exact Eventually.of_forall fun j => norm_nonneg (z j)
  by_cases hu : u = 0
  · rw [hu, norm_zero]
    exact le_liminf_of_le hb.isCoboundedUnder_ge (Eventually.of_forall fun j => norm_nonneg _)
  have hnu : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hq (j : ℕ) : inner ℝ (z j) u / ‖u‖ ≤ ‖z j‖ := by
    apply (div_le_iff₀ hnu).mpr
    apply (le_abs_self _).trans
    simpa only [Real.norm_eq_abs] using norm_inner_le_norm (𝕜 := ℝ) (z j) u
  have ht := (h u).div_const ‖u‖
  have he : inner ℝ u u / ‖u‖ = ‖u‖ := by
    rw [real_inner_self_eq_norm_sq, pow_two, mul_div_cancel_right₀ _ hnu.ne']
  rw [he] at ht
  apply (le_liminf_iff hb.isCoboundedUnder_ge hlo).mpr
  intro a ha
  filter_upwards [ht.eventually (lt_mem_nhds ha)] with j hj
  exact hj.trans_le (hq j)

theorem tendsto_of_weak_and_norm {z : ℕ → H} {u : H} (h : WeakConverges z u)
    (hn : Tendsto (fun j => ‖z j‖) atTop (𝓝 ‖u‖)) : Tendsto z atTop (𝓝 u) := by
  have ht := ((hn.pow 2).sub ((h u).const_mul 2)).add_const (‖u‖ ^ 2)
  change Tendsto (fun j => ‖z j‖ ^ 2 - 2 * inner ℝ (z j) u + ‖u‖ ^ 2) atTop
    (𝓝 (‖u‖ ^ 2 - 2 * inner ℝ u u + ‖u‖ ^ 2)) at ht
  have he : ‖u‖ ^ 2 - 2 * inner ℝ u u + ‖u‖ ^ 2 = 0 := by
    rw [real_inner_self_eq_norm_sq]
    ring
  have hs : Tendsto (fun j => ‖z j - u‖ ^ 2) atTop (𝓝 0) := by
    simpa only [norm_sub_sq_real, he] using ht
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hs.sqrt

end HotSpots.HilbertWeak
