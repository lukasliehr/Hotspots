import HotSpots.Spectrum.Forms.FormSpectralClassification
import HotSpots.Core.Interval.SpectralVariance
import HotSpots.Spectrum.Forms.WeightedEigenfunctionBridge
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! Equality in the spectral Rayleigh bound, proved from the actual spectral coefficients. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology

namespace HotSpots.Variational

variable {V H : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  (J : V →L[ℝ] H) (s : CompactSpectrum.OrderedData (resolvent J)) (hi : Function.Injective J)

include hi in
theorem eigenfunction_of_coefficient_support {ν : ℝ} {u : V} (hu : J u ≠ 0)
    (hsupport : ∀ i, formValue J s i ≠ ν → inner ℝ (J u) (s.basis i) = 0) :
    IsEigenfunction J ν u := by
  have hr : resolvent J ((1 + ν) • J u) = J u := by
    apply sub_eq_zero.mp
    apply eq_zero_of_basis_inner s.basis
    intro i
    rw [inner_sub_left]
    apply sub_eq_zero.mpr
    have hsym : inner ℝ (resolvent J ((1 + ν) • J u)) (s.basis i) =
        inner ℝ ((1 + ν) • J u) (resolvent J (s.basis i)) :=
      (resolvent_symmetric J) ((1 + ν) • J u) (s.basis i)
    rw [hsym, s.eigen i, real_inner_smul_right, real_inner_smul_left]
    by_cases he : formValue J s i = ν
    · have hτ : s.value i * (1 + ν) = 1 := by
        rw [← he, one_add_formValue, mul_inv_cancel₀ (s.positive i).ne']
      rw [← mul_assoc, hτ, one_mul]
    · rw [hsupport i he, mul_zero, mul_zero]
  have hl : lift J ((1 + ν) • J u) = u := hi hr
  refine ⟨hu, fun v => ?_⟩
  have h := lift_variational J ((1 + ν) • J u) v
  rw [hl, real_inner_smul_left] at h
  unfold energy
  linarith

include hi in
theorem rayleigh_equality_eigen (k : ℕ) {u : V} (hu : J u ≠ 0)
    (hzero : ∀ i, i < k → inner ℝ (J u) (s.basis i) = 0)
    (heq : energy J u u = formValue J s k * ‖J u‖ ^ 2) :
    IsEigenfunction J (formValue J s k) u := by
  have hs : HasSum (fun i => (formValue J s i - formValue J s k) * (inner ℝ (J u) (s.basis i)) ^ 2) 0 := by
    have h := (energy_series J s hi u).sub ((scalar_norm_series J s u).mul_left (formValue J s k))
    rw [heq, sub_self] at h
    convert h using 1 <;> first | rfl | (funext i; ring)
  have hn (i : ℕ) : 0 ≤ (formValue J s i - formValue J s k) * (inner ℝ (J u) (s.basis i)) ^ 2 := by
    by_cases hik : k ≤ i
    · exact mul_nonneg (sub_nonneg.mpr (formValue_monotone J s hik)) (sq_nonneg _)
    · rw [hzero i (lt_of_not_ge hik), zero_pow (by decide), mul_zero]
  apply eigenfunction_of_coefficient_support J s hi hu
  intro i hiν
  have hle := hs.summable.le_tsum i (fun j _ => hn j)
  rw [hs.tsum_eq] at hle
  have he := le_antisymm hle (hn i)
  have hz := (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hiν)
  nlinarith only [hz]

end HotSpots.Variational

namespace HotSpots.WeightedSobolev

variable {d : ℕ} {U : Set (Space d)} (W : Weight U) [IsFiniteMeasure (volume.restrict U)]
  (ho : IsOpen U) (hc : IsPreconnected U)
  (s : CompactSpectrum.OrderedData (Variational.resolvent (scalarMap W)))
  (hz : Variational.formValue (scalarMap W) s 0 = 0)

include ho hc hz in
theorem first_rayleigh_equality_eigen {u : graph W} (hu : scalarMap W u ≠ 0)
    (hm : (∫ x, scalarMap W u x ∂W.measure) = 0)
    (heq : energy W u u = Variational.formValue (scalarMap W) s 1 * ‖scalarMap W u‖ ^ 2) :
    IsFormEigenfunction W (Variational.formValue (scalarMap W) s 1) u := by
  have he₀ : Variational.IsEigenfunction (scalarMap W) 0 (Variational.formVector (scalarMap W) s 0) := by
    simpa only [hz] using Variational.formVector_eigen (scalarMap W) s 0
  obtain ⟨c, hc₀⟩ := zero_eigenfunction_smul_constant W ho hc he₀
  have hb : s.basis 0 = c • FiniteMean.oneL2 W.measure := by
    rw [← Variational.formVector_scalar (scalarMap W) s 0, hc₀, map_smul, constantOne_scalar]
  apply Variational.rayleigh_equality_eigen (scalarMap W) s (scalarMap_injective W ho) 1 hu
  · intro i hi
    have hi₀ : i = 0 := by omega
    rw [hi₀, hb, real_inner_smul_right, FiniteMean.inner_oneL2, hm, mul_zero]
  · simpa only [variational_energy] using heq

end HotSpots.WeightedSobolev
