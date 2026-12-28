import HotSpots.Heat.Semigroup.ExponentialDecaySeries
import HotSpots.Heat.Semigroup.FormHeat

/-! Parseval and the exact form energy series identify the scalar
exponential series and its shifted energy sum with the actual heat flow. -/

noncomputable section
set_option autoImplicit false
open scoped NNReal

namespace HotSpots.Spectral

theorem exponential_shift (q η t : ℝ) :
    Real.exp (-2 * (q + η) * t) = Real.exp (-2 * η * t) * Real.exp (-2 * q * t) := by
  rw [← Real.exp_add]
  congr 1
  ring

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable (b : HilbertBasis ι ℝ H) (μ : ι → ℝ) (hμ : ∀ i, 0 ≤ μ i)

theorem heat_norm_sq_series (t : ℝ≥0) (f : H) :
    HasSum (fun i => Real.exp (-2 * μ i * t) * (inner ℝ f (b i)) ^ 2)
      (‖heat b μ hμ t f‖ ^ 2) := by
  have h := b.hasSum_inner_mul_inner (heat b μ hμ t f) (heat b μ hμ t f)
  simpa only [real_inner_comm (heat b μ hμ t f) (b _), ← pow_two, heat_inner, mul_pow,
    heatFactor_sq, real_inner_self_eq_norm_sq, neg_mul] using h

theorem shifted_heat_norm_sq_series (η : ℝ) (t : ℝ≥0) (f : H) :
    HasSum (fun i => Real.exp (-2 * (μ i + η) * t) * (inner ℝ f (b i)) ^ 2)
      (Real.exp (-2 * η * t) * ‖heat b μ hμ t f‖ ^ 2) := by
  have h := (heat_norm_sq_series b μ hμ t f).mul_left (Real.exp (-2 * η * t))
  convert h using 1 <;> try rfl
  funext i
  rw [exponential_shift]
  ring

end HotSpots.Spectral

namespace HotSpots.Variational

variable {V H : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable (J : V →L[ℝ] H) (s : CompactSpectrum.OrderedData (resolvent J))
  (hJ : ‖J‖ ≤ 1) (hi : Function.Injective J)

theorem heat_energy_exponential_series (t : ℝ≥0) (ht : 0 < t) (f : H) :
    HasSum (fun i => formValue J s i * Real.exp (-2 * formValue J s i * t) * (inner ℝ f (s.basis i)) ^ 2)
      (energy J (heatLift J s hJ hi t ht f) (heatLift J s hJ hi t ht f)) := by
  have h := energy_series J s hi (heatLift J s hJ hi t ht f)
  convert h using 1
  funext i
  rw [heatLift_scalar, heatOperator_inner, mul_pow, Spectral.heatFactor_sq]
  simp only [neg_mul]
  ring

theorem shifted_heat_energy_series (η : ℝ) (t : ℝ≥0) (ht : 0 < t) (f : H) :
    HasSum (fun i => (formValue J s i + η) * Real.exp (-2 * (formValue J s i + η) * t) *
      (inner ℝ f (s.basis i)) ^ 2)
      (Real.exp (-2 * η * t) * (energy J (heatLift J s hJ hi t ht f) (heatLift J s hJ hi t ht f) +
        η * ‖heatOperator J s hJ t f‖ ^ 2)) := by
  have hn : HasSum (fun i => Real.exp (-2 * formValue J s i * t) * (inner ℝ f (s.basis i)) ^ 2)
      (‖heatOperator J s hJ t f‖ ^ 2) :=
    Spectral.heat_norm_sq_series s.basis (formValue J s) (formValue_nonneg J s hJ) t f
  have h := ((heat_energy_exponential_series J s hJ hi t ht f).add (hn.mul_left η)).mul_left
    (Real.exp (-2 * η * t))
  convert h using 1 <;> try rfl
  funext i
  rw [Spectral.exponential_shift]
  ring

end HotSpots.Variational
