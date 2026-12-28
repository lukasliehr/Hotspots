import HotSpots.Spectrum.Forms.FormDomainSeries

/-! # Ordered eigenvalues and series identities for compact form inclusions -/

noncomputable section
set_option autoImplicit false

namespace HotSpots.Variational

open Filter
open scoped Topology

variable {V H : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

def compactSpectrum (J : V →L[ℝ] H) (hd : DenseRange J) (hc : IsCompactOperator J)
    (hH : ¬ FiniteDimensional ℝ H) : CompactSpectrum.OrderedData (resolvent J) :=
  CompactSpectrum.orderedData (resolvent J) (resolvent_compact J hc)
    (resolvent_injective J hd) (resolvent_symmetric J) (resolvent_nonneg J) hH

variable (J : V →L[ℝ] H) (s : CompactSpectrum.OrderedData (resolvent J))

def formValue (n : ℕ) : ℝ := (s.value n)⁻¹ - 1

theorem one_add_formValue (n : ℕ) : 1 + formValue J s n = (s.value n)⁻¹ := by
  unfold formValue
  ring

theorem formValue_nonneg (hJ : ‖J‖ ≤ 1) (n : ℕ) : 0 ≤ formValue J s n := by
  have hτ := resolvent_eigenvalue_le_one J hJ (s.basis.orthonormal.ne_zero n) (s.eigen n)
  have h := (one_le_inv₀ (s.positive n)).mpr hτ
  exact sub_nonneg.mpr h

theorem formValue_monotone : Monotone (formValue J s) := by
  intro m n hmn
  exact sub_le_sub_right ((inv_le_inv₀ (s.positive m) (s.positive n)).mpr (s.antitone hmn)) 1

theorem formValue_tendsto_atTop : Tendsto (formValue J s) atTop atTop := by
  have hτ : Tendsto s.value atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨s.tendsto_zero, Eventually.of_forall s.positive⟩
  have hInv := tendsto_inv_nhdsGT_zero.comp hτ
  change Tendsto (fun n => (s.value n)⁻¹ + (-1)) atTop atTop
  exact tendsto_atTop_add_const_right _ (-1) hInv

def formVector (n : ℕ) : V := eigenLift J s.basis s.value n

theorem formVector_scalar (n : ℕ) : J (formVector J s n) = s.basis n :=
  eigenLift_scalar J s.basis s.value s.positive s.eigen n

theorem formVector_eigen (n : ℕ) : IsEigenfunction J (formValue J s n) (formVector J s n) :=
  eigenLift_isEigenfunction J s.basis s.value s.positive s.eigen n

theorem norm_series (hi : Function.Injective J) (u : V) :
    HasSum (fun n => (1 + formValue J s n) * (inner ℝ (J u) (s.basis n)) ^ 2) (‖u‖ ^ 2) := by
  simpa only [one_add_formValue] using form_parseval J s.basis s.value s.positive s.eigen hi u

theorem energy_series (hi : Function.Injective J) (u : V) :
    HasSum (fun n => formValue J s n * (inner ℝ (J u) (s.basis n)) ^ 2) (energy J u u) :=
  energy_parseval J s.basis s.value s.positive s.eigen hi u

theorem scalar_norm_series (u : V) :
    HasSum (fun n => (inner ℝ (J u) (s.basis n)) ^ 2) (‖J u‖ ^ 2) :=
  scalar_parseval J s.basis u

theorem form_domain_iff (hi : Function.Injective J) (f : H) :
    f ∈ Set.range J ↔
      Summable (fun n => (1 + formValue J s n) * (inner ℝ f (s.basis n)) ^ 2) := by
  simpa only [one_add_formValue] using mem_range_iff_summable J s.basis s.value s.positive s.eigen hi f

end HotSpots.Variational
