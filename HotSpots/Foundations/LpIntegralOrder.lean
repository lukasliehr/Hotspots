import HotSpots.Foundations.ConstantMode
import Mathlib.MeasureTheory.Function.LpOrder
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! Bochner integration preserves the actual almost-everywhere L2 order.
The exceptional set may depend on the integration parameter. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
namespace HotSpots.OrderL2
variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β}

local instance orderedModule : IsOrderedModule ℝ (Lp ℝ 2 μ) :=
  IsOrderedModule.of_smul_nonneg (fun c hc f hf => by
    apply (Lp.coeFn_nonneg _).mp
    filter_upwards [(Lp.coeFn_nonneg f).mpr hf, Lp.coeFn_smul c f] with x hx he
    rw [he, Pi.smul_apply, smul_eq_mul]
    exact mul_nonneg hc hx)

theorem integral_nonnegative {F : β → Lp ℝ 2 μ}
    (hF : ∀ᵐ t ∂ν, ∀ᵐ x ∂μ, 0 ≤ F t x) :
    ∀ᵐ x ∂μ, 0 ≤ (∫ t, F t ∂ν) x := by
  apply (Lp.coeFn_nonneg _).mpr
  exact integral_nonneg_of_ae (hF.mono fun t ht => (Lp.coeFn_nonneg (F t)).mp ht)

theorem integral_order {F G : β → Lp ℝ 2 μ} (hF : Integrable F ν) (hG : Integrable G ν)
    (hFG : ∀ᵐ t ∂ν, ∀ᵐ x ∂μ, F t x ≤ G t x) :
    ∀ᵐ x ∂μ, (∫ t, F t ∂ν) x ≤ (∫ t, G t ∂ν) x := by
  apply (Lp.coeFn_le _ _).mpr
  exact integral_mono_ae hF hG (hFG.mono fun t ht => (Lp.coeFn_le (F t) (G t)).mp ht)

theorem intervalIntegral_order {F G : ℝ → Lp ℝ 2 μ} {a b : ℝ} (hab : a ≤ b)
    (hF : IntervalIntegrable F volume a b) (hG : IntervalIntegrable G volume a b)
    (hFG : ∀ t ∈ Icc a b, ∀ᵐ x ∂μ, F t x ≤ G t x) :
    ∀ᵐ x ∂μ, (∫ t in a..b, F t) x ≤ (∫ t in a..b, G t) x := by
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
  exact integral_order hF.1 hG.1 ((ae_restrict_mem measurableSet_Ioc).mono
    fun t ht => hFG t (Ioc_subset_Icc_self ht))

theorem intervalIntegral_nonnegative {F : ℝ → Lp ℝ 2 μ} {a b : ℝ} (hab : a ≤ b)
    (hF : ∀ t ∈ Icc a b, ∀ᵐ x ∂μ, 0 ≤ F t x) :
    ∀ᵐ x ∂μ, 0 ≤ (∫ t in a..b, F t) x := by
  rw [intervalIntegral.integral_of_le hab]
  exact integral_nonnegative ((ae_restrict_mem measurableSet_Ioc).mono
    fun t ht => hF t (Ioc_subset_Icc_self ht))

theorem intervalIntegral_upper_bound [IsFiniteMeasure μ] {F : ℝ → Lp ℝ 2 μ}
    {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hF : IntervalIntegrable F volume a b) (hg : IntervalIntegrable g volume a b)
    (hbound : ∀ t ∈ Icc a b, ∀ᵐ x ∂μ, F t x ≤ g t) :
    ∀ᵐ x ∂μ, (∫ t in a..b, F t) x ≤ ∫ t in a..b, g t := by
  have hle := intervalIntegral_order hab hF (⟨hg.1.smul_const (FiniteMean.oneL2 μ), hg.2.smul_const (FiniteMean.oneL2 μ)⟩) (fun t ht => by
    filter_upwards [hbound t ht, FiniteMean.smul_oneL2_ae μ (g t)] with x hx he
    rwa [he])
  rw [intervalIntegral.integral_smul_const] at hle
  filter_upwards [hle, FiniteMean.smul_oneL2_ae μ (∫ t in a..b, g t)] with x hx he
  rwa [he] at hx

end HotSpots.OrderL2
