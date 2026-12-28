import HotSpots.Heat.Approximation.HilbertWeakSubsequence

/-! Weak convergence passes through bounded linear functionals and maps. -/

noncomputable section
set_option autoImplicit false
open Filter
open scoped Topology

namespace HotSpots.HilbertWeak

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

theorem WeakConverges.functional {z : ℕ → E} {u : E} (h : WeakConverges z u)
    (L : E →L[ℝ] ℝ) : Tendsto (fun j => L (z j)) atTop (𝓝 (L u)) := by
  have ht := h ((InnerProductSpace.toDual ℝ E).symm L)
  have he (x : E) : inner ℝ x ((InnerProductSpace.toDual ℝ E).symm L) = L x := by
    rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]
  simpa only [he] using ht

theorem WeakConverges.map {z : ℕ → E} {u : E} (h : WeakConverges z u)
    (L : E →L[ℝ] F) : WeakConverges (fun j => L (z j)) (L u) := by
  intro y
  have ht := h.functional ((innerSL ℝ y).comp L)
  simpa only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, real_inner_comm] using ht

theorem WeakConverges.subseq {z : ℕ → E} {u : E} (h : WeakConverges z u)
    {ns : ℕ → ℕ} (hns : StrictMono ns) : WeakConverges (fun j => z (ns j)) u :=
  fun y => (h y).comp hns.tendsto_atTop

end HotSpots.HilbertWeak
