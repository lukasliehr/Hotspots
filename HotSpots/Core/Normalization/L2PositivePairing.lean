import HotSpots.Heat.Semigroup.TruncationTests
import HotSpots.Sobolev.Compactness.FiniteMean

/-! Monotonicity and bounded-input estimates for positive L2 test densities. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Filter
namespace HotSpots.OrderL2

theorem inner_mono_ae {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (ρ f g : Lp ℝ 2 μ) (hρ : ∀ᵐ x ∂μ, 0 ≤ ρ x) (hfg : ∀ᵐ x ∂μ, f x ≤ g x) :
    inner ℝ ρ f ≤ inner ℝ ρ g := by
  have hn : ∀ᵐ x ∂μ, 0 ≤ (g - f) x := by
    filter_upwards [hfg, Lp.coeFn_sub g f] with x hx he
    rw [he, Pi.sub_apply]
    exact sub_nonneg.mpr hx
  have hh := inner_nonneg ρ (g - f) hρ hn
  rw [inner_sub_right] at hh
  exact sub_nonneg.mp hh

theorem inner_le_constant {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    (ρ f : Lp ℝ 2 μ) (hρ : ∀ᵐ x ∂μ, 0 ≤ ρ x) {M : ℝ}
    (hf : ∀ᵐ x ∂μ, f x ≤ M) : inner ℝ ρ f ≤ M * inner ℝ ρ (FiniteMean.oneL2 μ) := by
  have hh : ∀ᵐ x ∂μ, f x ≤ (M • FiniteMean.oneL2 μ) x := by
    filter_upwards [hf, FiniteMean.oneL2_ae μ, Lp.coeFn_smul M (FiniteMean.oneL2 μ)] with x hx h1 he
    simpa only [he, Pi.smul_apply, smul_eq_mul, h1, mul_one] using hx
  simpa only [real_inner_smul_right] using inner_mono_ae ρ f (M • FiniteMean.oneL2 μ) hρ hh

end HotSpots.OrderL2
