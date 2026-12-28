import HotSpots.Heat.Semigroup.HeatEnergyBounds
import HotSpots.Spectrum.Forms.FormSpectralClassification

/-! # Spectral heat flow in the actual form domain -/

noncomputable section
set_option autoImplicit false

namespace HotSpots.Variational

open scoped NNReal

variable {V H : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

variable (J : V →L[ℝ] H) (s : CompactSpectrum.OrderedData (resolvent J)) (hJ : ‖J‖ ≤ 1)

def heatOperator (t : ℝ≥0) : H →L[ℝ] H :=
  Spectral.heat s.basis (formValue J s) (formValue_nonneg J s hJ) t

theorem heatOperator_inner (t : ℝ≥0) (f : H) (n : ℕ) :
    inner ℝ (heatOperator J s hJ t f) (s.basis n) =
      Spectral.heatFactor (formValue J s n) t * inner ℝ f (s.basis n) :=
  Spectral.heat_inner _ _ _ _ _ _

theorem heatOperator_norm_le (t : ℝ≥0) (f : H) : ‖heatOperator J s hJ t f‖ ≤ ‖f‖ :=
  Spectral.heat_norm_le _ _ _ _ _

theorem heatOperator_zero : heatOperator J s hJ 0 = ContinuousLinearMap.id ℝ H :=
  Spectral.heat_zero _ _ _

theorem heatOperator_add (t u : ℝ≥0) :
    heatOperator J s hJ (t + u) = (heatOperator J s hJ t).comp (heatOperator J s hJ u) :=
  Spectral.heat_add _ _ _ _ _

theorem heatOperator_selfAdjoint (t : ℝ≥0) : IsSelfAdjoint (heatOperator J s hJ t) :=
  Spectral.heat_selfAdjoint _ _ _ _

theorem heatOperator_continuous (f : H) : Continuous (fun t : ℝ≥0 => heatOperator J s hJ t f) :=
  Spectral.heat_continuous _ _ _ _

theorem heatOperator_hasSum (t : ℝ≥0) (f : H) :
    HasSum (fun n => (Spectral.heatFactor (formValue J s n) t * inner ℝ f (s.basis n)) • s.basis n)
      (heatOperator J s hJ t f) :=
  Spectral.heat_hasSum _ _ _ _ _

theorem heatOperator_eigenvector (t : ℝ≥0) {ν : ℝ} {u : V} (hu : IsEigenfunction J ν u) :
    heatOperator J s hJ t (J u) = Spectral.heatFactor ν t • J u := by
  apply Spectral.basis_ext s.basis
  intro n
  rw [heatOperator_inner, real_inner_smul_left]
  by_cases hn : formValue J s n = ν
  · rw [hn]
  · have hz : inner ℝ (J u) (s.basis n) = 0 :=
      (mul_eq_zero.mp (eigen_coefficient_identity J s hu n)).resolve_left (sub_ne_zero.mpr (Ne.symm hn))
    rw [hz, mul_zero, mul_zero]

theorem heat_weighted_coefficients_summable (t : ℝ≥0) (ht : 0 < t) (f : H) :
    Summable (fun n => (1 + formValue J s n) *
      (inner ℝ (heatOperator J s hJ t f) (s.basis n)) ^ 2) := by
  have hf : Summable (fun n => (inner ℝ f (s.basis n)) ^ 2) := by
    simpa only [real_inner_comm f (s.basis _), ← pow_two] using
      s.basis.summable_inner_mul_inner f f
  apply Summable.of_nonneg_of_le (fun n =>
    mul_nonneg (by have := formValue_nonneg J s hJ n; linarith) (sq_nonneg _))
    (g := fun n => (1 + formValue J s n) * (inner ℝ (heatOperator J s hJ t f) (s.basis n)) ^ 2)
    (f := fun n => (1 + Spectral.energyBound t) * (inner ℝ f (s.basis n)) ^ 2)
  · intro n
    rw [heatOperator_inner, mul_pow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (Spectral.heatFactor_form_le (formValue_nonneg J s hJ n) t ht) (sq_nonneg _)
  · exact hf.mul_left _

theorem heat_mem_range (hi : Function.Injective J) (t : ℝ≥0) (ht : 0 < t) (f : H) :
    heatOperator J s hJ t f ∈ Set.range J :=
  (form_domain_iff J s hi _).mpr (heat_weighted_coefficients_summable J s hJ t ht f)

def heatLift (hi : Function.Injective J) (t : ℝ≥0) (ht : 0 < t) (f : H) : V :=
  (heat_mem_range J s hJ hi t ht f).choose

theorem heatLift_scalar (hi : Function.Injective J) (t : ℝ≥0) (ht : 0 < t) (f : H) :
    J (heatLift J s hJ hi t ht f) = heatOperator J s hJ t f :=
  (heat_mem_range J s hJ hi t ht f).choose_spec

theorem heatLift_unique (hi : Function.Injective J) (t : ℝ≥0) (ht : 0 < t) (f : H)
    (u : V) (hu : J u = heatOperator J s hJ t f) : u = heatLift J s hJ hi t ht f :=
  hi (hu.trans (heatLift_scalar J s hJ hi t ht f).symm)

theorem heatLift_energy_le (hi : Function.Injective J) (t : ℝ≥0) (ht : 0 < t) (f : H) :
    energy J (heatLift J s hJ hi t ht f) (heatLift J s hJ hi t ht f) ≤
      (2 * Real.exp 1 * (t : ℝ))⁻¹ * ‖f‖ ^ 2 := by
  have hl := energy_series J s hi (heatLift J s hJ hi t ht f)
  have hf : HasSum (fun n => (inner ℝ f (s.basis n)) ^ 2) (‖f‖ ^ 2) := by
    simpa only [real_inner_comm f (s.basis _), ← pow_two, real_inner_self_eq_norm_sq] using
      s.basis.hasSum_inner_mul_inner f f
  have hr := hf.mul_left (Spectral.energyBound t)
  change _ ≤ Spectral.energyBound t * ‖f‖ ^ 2
  rw [← hl.tsum_eq, ← hr.tsum_eq]
  apply Summable.tsum_le_tsum _ hl.summable hr.summable
  intro n
  rw [heatLift_scalar, heatOperator_inner, mul_pow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (Spectral.heatFactor_energy_le (formValue J s n) t ht) (sq_nonneg _)

end HotSpots.Variational
