import HotSpots.Spectrum.Forms.FormMinMax

/-! # Completeness of the eigenvalue list and its bottom spectral gap -/

noncomputable section
set_option autoImplicit false

namespace HotSpots.Variational

open Filter
open scoped Topology

variable {V H : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace V] [CompleteSpace H] in
theorem energy_comm (J : V →L[ℝ] H) (u v : V) : energy J u v = energy J v u := by
  unfold energy
  rw [real_inner_comm v u, real_inner_comm (J v) (J u)]

variable (J : V →L[ℝ] H) (s : CompactSpectrum.OrderedData (resolvent J))

theorem eigen_coefficient_identity {ν : ℝ} {u : V} (hu : IsEigenfunction J ν u) (n : ℕ) :
    (ν - formValue J s n) * inner ℝ (J u) (s.basis n) = 0 := by
  have h₁ := hu.2 (formVector J s n)
  have h₂ := (formVector_eigen J s n).2 u
  rw [formVector_scalar] at h₁ h₂
  rw [energy_comm J (formVector J s n) u, real_inner_comm (J u) (s.basis n)] at h₂
  nlinarith

theorem eigenvalue_index {ν : ℝ} {u : V} (hu : IsEigenfunction J ν u) :
    ∃ n, formValue J s n = ν := by
  have hcoeff : ∃ n, inner ℝ (J u) (s.basis n) ≠ 0 := by
    by_contra h
    push Not at h
    exact hu.1 (eq_zero_of_basis_inner s.basis (J u) h)
  obtain ⟨n, hn⟩ := hcoeff
  exact ⟨n, (sub_eq_zero.mp ((mul_eq_zero.mp (eigen_coefficient_identity J s hu n)).resolve_right hn)).symm⟩

theorem eigenvalue_multiplicity_finite (ν : ℝ) : {n | formValue J s n = ν}.Finite := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((formValue_tendsto_atTop J s).eventually (eventually_gt_atTop ν))
  apply (Set.finite_Iio N).subset
  intro n hn
  change n < N
  by_contra hnN
  have h := hN n (le_of_not_gt hnN)
  change formValue J s n = ν at hn
  rw [hn] at h
  exact (lt_irrefl ν) h

theorem value_zero_of_zero_eigenfunction (hJ : ‖J‖ ≤ 1) {c : V} (hc : IsEigenfunction J 0 c) :
    formValue J s 0 = 0 := by
  obtain ⟨n, hn⟩ := eigenvalue_index J s hc
  exact le_antisymm (hn ▸ formValue_monotone J s (Nat.zero_le n)) (formValue_nonneg J s hJ 0)

theorem first_positive_of_simple_zero (hJ : ‖J‖ ≤ 1) {c : V} (hc : IsEigenfunction J 0 c)
    (hzero : ∀ u : V, energy J u u = 0 → ∃ a : ℝ, J u = a • J c) :
    0 < formValue J s 1 := by
  have h0 := value_zero_of_zero_eigenfunction J s hJ hc
  apply lt_of_le_of_ne (formValue_nonneg J s hJ 1)
  intro h1
  have hEz (n : ℕ) (hn : formValue J s n = 0) : energy J (formVector J s n) (formVector J s n) = 0 := by
    rw [(formVector_eigen J s n).2, hn, zero_mul]
  obtain ⟨a, ha⟩ := hzero _ (hEz 0 h0)
  obtain ⟨b, hb⟩ := hzero _ (hEz 1 h1.symm)
  rw [formVector_scalar] at ha hb
  have ha0 : a ≠ 0 := by
    intro h
    apply s.basis.orthonormal.ne_zero 0
    simp only [ha, h, zero_smul]
  have hb0 : b ≠ 0 := by
    intro h
    apply s.basis.orthonormal.ne_zero 1
    simp only [hb, h, zero_smul]
  have hinner := s.basis.orthonormal.inner_eq_zero (by decide : (0 : ℕ) ≠ 1)
  rw [ha, hb, real_inner_smul_left, real_inner_smul_right] at hinner
  exact (mul_ne_zero ha0 (mul_ne_zero hb0 (real_inner_self_pos.mpr hc.1).ne')) hinner

theorem ground_positive_of_zero_excluded (hJ : ‖J‖ ≤ 1)
    (hz : ∀ u : V, energy J u u = 0 → J u = 0) : 0 < formValue J s 0 := by
  apply lt_of_le_of_ne (formValue_nonneg J s hJ 0)
  intro h
  have he := (formVector_eigen J s 0).2 (formVector J s 0)
  rw [← h, zero_mul] at he
  exact (formVector_eigen J s 0).1 (hz _ he)

end HotSpots.Variational
