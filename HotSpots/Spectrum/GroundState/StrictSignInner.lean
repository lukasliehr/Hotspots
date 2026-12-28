import HotSpots.Heat.Semigroup.TruncationTests

/-! Strictly signed L2 functions cannot be orthogonal unless one is zero. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Filter

namespace HotSpots.OrderL2

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

theorem inner_pos_of_pos_of_nonneg (f g : Lp ℝ 2 μ)
    (hf : ∀ᵐ x ∂μ, 0 < f x) (hg : ∀ᵐ x ∂μ, 0 ≤ g x) (hgne : g ≠ 0) :
    0 < inner ℝ f g := by
  have hnonneg := inner_nonneg f g (hf.mono fun _ hx => hx.le) hg
  by_contra hn
  have hz : inner ℝ f g = 0 := le_antisymm (not_lt.mp hn) hnonneg
  have hi : Integrable (fun x => f x * g x) μ := (Lp.memLp f).integrable_mul (Lp.memLp g)
  have hp : ∀ᵐ x ∂μ, 0 ≤ f x * g x := by
    filter_upwards [hf, hg] with x hx hy
    exact mul_nonneg hx.le hy
  have hzero : (∫ x, f x * g x ∂μ) = 0 := by
    simpa [L2.inner_def, RCLike.inner_apply, mul_comm] using hz
  have hprod := (integral_eq_zero_iff_of_nonneg_ae hp hi).mp hzero
  apply hgne
  apply Lp.ext
  filter_upwards [hprod, hf, Lp.coeFn_zero ℝ 2 μ] with x hx hfx hzx
  rw [hzx, Pi.zero_apply]
  exact (mul_eq_zero.mp hx).resolve_left hfx.ne'

theorem neg_ae_pos_of_ae_neg (f : Lp ℝ 2 μ) (hf : ∀ᵐ x ∂μ, f x < 0) :
    ∀ᵐ x ∂μ, 0 < (-f) x := by
  filter_upwards [hf, Lp.coeFn_neg f] with x hx hneg
  rw [hneg, Pi.neg_apply]
  exact neg_pos.mpr hx

theorem inner_ne_zero_of_pos_of_strict_sign (f g : Lp ℝ 2 μ)
    (hf : ∀ᵐ x ∂μ, 0 < f x)
    (hg : (∀ᵐ x ∂μ, 0 < g x) ∨ (∀ᵐ x ∂μ, g x < 0)) (hgne : g ≠ 0) :
    inner ℝ f g ≠ 0 := by
  rcases hg with hg | hg
  · exact (inner_pos_of_pos_of_nonneg f g hf (hg.mono fun _ hx => hx.le) hgne).ne'
  · have h := inner_pos_of_pos_of_nonneg f (-g) hf
      ((neg_ae_pos_of_ae_neg g hg).mono fun _ hx => hx.le) (neg_ne_zero.mpr hgne)
    rw [inner_neg_right] at h
    exact (neg_pos.mp h).ne

theorem inner_ne_zero_of_strict_sign (f g : Lp ℝ 2 μ)
    (hf : (∀ᵐ x ∂μ, 0 < f x) ∨ (∀ᵐ x ∂μ, f x < 0))
    (hg : (∀ᵐ x ∂μ, 0 < g x) ∨ (∀ᵐ x ∂μ, g x < 0)) (hgne : g ≠ 0) :
    inner ℝ f g ≠ 0 := by
  rcases hf with hf | hf
  · exact inner_ne_zero_of_pos_of_strict_sign f g hf hg hgne
  · have h := inner_ne_zero_of_pos_of_strict_sign (-f) g (neg_ae_pos_of_ae_neg f hf) hg hgne
    simpa only [inner_neg_left, neg_ne_zero] using h

end HotSpots.OrderL2
