import HotSpots.Heat.Semigroup.SpectralHeatSemigroup

/-! Strong convergence of bounded spectral multipliers, proved from Parseval
and a summable bound on the squared coefficients of the actual input. -/

noncomputable section
set_option autoImplicit false

namespace HotSpots.Spectral

open Filter
open scoped Topology

variable {H ι κ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem multiplier_tendsto (b : HilbertBasis ι ℝ H) (f : H)
    (u : κ → H) (v : H) (a : κ → ι → ℝ) (c : ι → ℝ) (l : Filter κ)
    (hu : ∀ k i, inner ℝ (u k) (b i) = a k i * inner ℝ f (b i))
    (hv : ∀ i, inner ℝ v (b i) = c i * inner ℝ f (b i))
    (ha : ∀ k i, |a k i| ≤ 1) (hc : ∀ i, |c i| ≤ 1)
    (hlim : ∀ i, Tendsto (fun k => a k i) l (𝓝 (c i))) :
    Tendsto u l (𝓝 v) := by
  have hsum : Summable (fun i => 4 * (inner ℝ f (b i)) ^ 2) := by
    have h : Summable (fun i => (inner ℝ f (b i)) ^ 2) := by
      simpa only [real_inner_comm f (b _), ← pow_two] using b.summable_inner_mul_inner f f
    exact h.mul_left 4
  have herr (k : κ) :
      HasSum (fun i => (a k i - c i) ^ 2 * (inner ℝ f (b i)) ^ 2) (‖u k - v‖ ^ 2) := by
    have hi (i : ι) : inner ℝ (u k - v) (b i) =
        (a k i - c i) * inner ℝ f (b i) := by
      rw [inner_sub_left, hu, hv, sub_mul]
    simpa only [real_inner_comm (u k - v) (b _), ← pow_two, hi, mul_pow,
      real_inner_self_eq_norm_sq] using b.hasSum_inner_mul_inner (u k - v) (u k - v)
  have hterm (i : ι) : Tendsto
      (fun k => (a k i - c i) ^ 2 * (inner ℝ f (b i)) ^ 2) l (𝓝 (0 : ℝ)) := by
    simpa only [sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul] using
      (((hlim i).sub_const (c i)).pow 2).mul_const ((inner ℝ f (b i)) ^ 2)
  have hbound (k : κ) (i : ι) :
      ‖(a k i - c i) ^ 2 * (inner ℝ f (b i)) ^ 2‖ ≤ 4 * (inner ℝ f (b i)) ^ 2 := by
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    have hai := abs_le.mp (ha k i)
    have hci := abs_le.mp (hc i)
    nlinarith [sq_nonneg (a k i - c i - 2), sq_nonneg (a k i - c i + 2),
      mul_nonneg (by linarith : 0 ≤ 2 - (a k i - c i))
        (by linarith : 0 ≤ 2 + (a k i - c i))]
  have h := tendsto_tsum_of_dominated_convergence hsum hterm (Eventually.of_forall hbound)
  simp only [tsum_zero] at h
  have hn : Tendsto (fun k => ‖u k - v‖ ^ 2) l (𝓝 0) := by
    convert h using 1
    funext k
    exact (herr k).tsum_eq.symm
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hs := Real.continuous_sqrt.continuousAt.tendsto.comp hn
  simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, abs_norm, Real.sqrt_zero] using hs

end HotSpots.Spectral
