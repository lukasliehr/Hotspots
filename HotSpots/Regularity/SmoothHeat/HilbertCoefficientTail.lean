import HotSpots.Regularity.SmoothHeat.HilbertFiniteMultiplier
import Mathlib.Algebra.BigOperators.Intervals

/-! The actual Hilbert coefficient tail tends to zero, and its coefficients
agree with the original input beyond the finite projection. -/
noncomputable section
set_option autoImplicit false
open Filter
open scoped Topology

namespace HotSpots.Spectral
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  (b : HilbertBasis ℕ ℝ H)

def finiteProjection (N : ℕ) (f : H) : H := ∑ i ∈ Finset.range N, inner ℝ f (b i) • b i

theorem finiteProjection_tendsto (f : H) : Tendsto (fun N => finiteProjection b N f) atTop (𝓝 f) := by
  have h := (b.hasSum_repr f).tendsto_sum_nat
  simpa only [finiteProjection, b.repr_apply_apply, real_inner_comm f (b _)] using h

theorem finiteProjection_inner_zero (N i : ℕ) (hi : N ≤ i) (f : H) :
    inner ℝ (finiteProjection b N f) (b i) = 0 := by
  classical
  simp only [finiteProjection, sum_inner, real_inner_smul_left, orthonormal_iff_ite.mp b.orthonormal]
  apply Finset.sum_eq_zero
  intro j hj
  have hji : j ≠ i := by have := Finset.mem_range.mp hj; omega
  simp [hji]

def coefficientTail (N : ℕ) (f : H) : H := f - finiteProjection b N f

theorem coefficientTail_inner (N i : ℕ) (hi : N ≤ i) (f : H) :
    inner ℝ (coefficientTail b N f) (b i) = inner ℝ f (b i) := by
  rw [coefficientTail, inner_sub_left, finiteProjection_inner_zero b N i hi, sub_zero]

theorem coefficientTail_norm_tendsto (f : H) :
    Tendsto (fun N => ‖coefficientTail b N f‖) atTop (𝓝 0) := by
  simpa only [coefficientTail, sub_self, norm_zero] using
    ((tendsto_const_nhds : Tendsto (fun _ : ℕ => f) atTop (𝓝 f)).sub
      (finiteProjection_tendsto b f)).norm

theorem finite_tail_norm_le (N M : ℕ) (f : H) (a : ℕ → ℝ) {C : ℝ}
    (hC : 0 ≤ C) (ha : ∀ i ∈ Finset.Ico N M, ‖a i‖ ≤ C) :
    ‖∑ i ∈ Finset.Ico N M, (a i * inner ℝ f (b i)) • b i‖ ≤
      C * ‖coefficientTail b N f‖ := by
  have h := finite_multiplier_norm_le_input b (Finset.Ico N M) (coefficientTail b N f) a hC ha
  convert h using 1
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [coefficientTail_inner b N i (Finset.mem_Ico.mp hi).1]

end HotSpots.Spectral
