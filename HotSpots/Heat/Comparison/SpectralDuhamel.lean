import HotSpots.UpperBound.SpectralHeatIntegral
import HotSpots.Heat.Semigroup.FormHeat

/-! Duhamel's identity for a genuine spectral heat and an operator-domain
residual. The resonance case is included and needs no spectral gap. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology NNReal
namespace HotSpots.Spectral
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  (b : HilbertBasis ℕ ℝ H) (lam : ℕ → ℝ) (hlam : ∀ i, 0 ≤ lam i)

theorem integral_exp_linear_residual (c u L : ℝ) :
    (∫ t in (0 : ℝ)..L, Real.exp (c * t) * (c * u)) = (Real.exp (c * L) - 1) * u := by
  by_cases hc : c = 0
  · simp [hc]
  · rw [intervalIntegral.integral_mul_const, integral_exp_linear c L hc]
    field_simp

theorem stationary_duhamel (μ : ℝ) (u R : H)
    (hR : ∀ i, inner ℝ R (b i) = (μ - lam i) * inner ℝ u (b i))
    {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (μ * t) • heat b lam hlam t.toNNReal u - u = finiteHeatIntegral b lam hlam μ R t := by
  apply basis_ext b
  intro i
  rw [inner_sub_left, real_inner_smul_left, heat_inner, heatFactor, Real.coe_toNNReal t ht,
    ← mul_assoc, ← Real.exp_add, finiteHeatIntegral_inner]
  have hexp : μ * t + -lam i * t = (μ - lam i) * t := by ring
  rw [hexp]
  have he : (∫ s in (0 : ℝ)..t, inner ℝ (Real.exp (μ * s) • heat b lam hlam s.toNNReal R) (b i)) =
      ∫ s in (0 : ℝ)..t, Real.exp ((μ - lam i) * s) * ((μ - lam i) * inner ℝ u (b i)) := by
    apply intervalIntegral.integral_congr
    intro s hs
    have hs0 : 0 ≤ s := (uIcc_of_le ht ▸ hs).1
    dsimp only
    rw [real_inner_smul_left, heat_inner, heatFactor, Real.coe_toNNReal s hs0,
      ← mul_assoc, ← Real.exp_add, hR i]
    congr 2
    ring
  rw [he, integral_exp_linear_residual]
  ring

end HotSpots.Spectral

namespace HotSpots.Variational
variable {V H : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  (J : V →L[ℝ] H) (s : CompactSpectrum.OrderedData (resolvent J)) (hJ : ‖J‖ ≤ 1)

theorem residual_coefficient (μ : ℝ) (u : V) (R : H)
    (hu : ∀ v : V, energy J u v = inner ℝ (μ • J u - R) (J v)) (i : ℕ) :
    inner ℝ R (s.basis i) = (μ - formValue J s i) * inner ℝ (J u) (s.basis i) := by
  have he := hu (formVector J s i)
  have hv := (formVector_eigen J s i).2 u
  rw [formVector_scalar, inner_sub_left, real_inner_smul_left] at he
  rw [energy_comm, formVector_scalar, real_inner_comm (J u) (s.basis i)] at hv
  nlinarith

theorem stationary_duhamel (μ : ℝ) (u : V) (R : H)
    (hu : ∀ v : V, energy J u v = inner ℝ (μ • J u - R) (J v))
    {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (μ * t) • heatOperator J s hJ t.toNNReal (J u) - J u =
      ∫ r in (0 : ℝ)..t, Real.exp (μ * r) • heatOperator J s hJ r.toNNReal R :=
  Spectral.stationary_duhamel s.basis (formValue J s) (formValue_nonneg J s hJ)
    μ (J u) R (residual_coefficient J s μ u R hu) ht

end HotSpots.Variational
