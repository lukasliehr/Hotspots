import HotSpots.Core.Interval.FormGroundProjection

/-! Quantitative ground projection from the actual form energy defect. -/
noncomputable section
set_option autoImplicit false
namespace HotSpots.Variational
variable {V H : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

theorem energy_ground_concentration (J : V →L[ℝ] H)
    (s : CompactSpectrum.OrderedData (resolvent J)) (hi : Function.Injective J)
    {γ : ℝ} (hgap : formValue J s 0 + γ ≤ formValue J s 1) (u : V) :
    γ * ‖J u - Spectral.groundProjection s.basis (J u)‖ ^ 2 ≤
      energy J u u - formValue J s 0 * ‖J u‖ ^ 2 := by
  let c := inner ℝ (J u) (s.basis 0)
  let g := formVector J s 0
  let r := u - c • g
  have hg : J g = s.basis 0 := formVector_scalar J s 0
  have hr : J r = J u - c • s.basis 0 := by simp only [r, map_sub, map_smul, hg]
  have hgg : inner ℝ (s.basis 0) (s.basis 0) = 1 := by
    rw [real_inner_self_eq_norm_sq, s.basis.orthonormal.1 0, one_pow]
  have hzero : inner ℝ (J r) (s.basis 0) = 0 := by
    rw [hr, inner_sub_left, real_inner_smul_left, hgg, mul_one]
    exact sub_self c
  have hb := energy_ge_of_coefficients_zero J s hi 1 r (by
    intro i hi
    have he : i = 0 := by omega
    subst i
    exact hzero)
  have hnorm : ‖J r‖ ^ 2 = ‖J u‖ ^ 2 - c ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, hr]
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      hgg, real_inner_self_eq_norm_sq, ← real_inner_comm (s.basis 0) (J u),
      norm_smul, s.basis.orthonormal.1 0, mul_one, Real.norm_eq_abs, sq_abs]
    change ‖J u‖ ^ 2 - c * c - (c * c - c ^ 2) = ‖J u‖ ^ 2 - c ^ 2
    ring
  have hEu : energy J g u = formValue J s 0 * c := by
    rw [(formVector_eigen J s 0).2, hg, ← real_inner_comm (s.basis 0) (J u)]
  have hEg : energy J g g = formValue J s 0 := by
    rw [(formVector_eigen J s 0).2, hg, hgg, mul_one]
  have hE : energy J r r = energy J u u - formValue J s 0 * c ^ 2 := by
    have hEu' : energy J u g = formValue J s 0 * c := (energy_comm J u g).trans hEu
    have hexpand : energy J r r = energy J u u - c * energy J u g -
        c * energy J g u + c ^ 2 * energy J g g := by
      simp only [r, energy, map_sub, map_smul, inner_sub_left, inner_sub_right,
        real_inner_smul_left, real_inner_smul_right]
      ring
    rw [hexpand, hEu, hEu', hEg]
    ring
  have hh := mul_le_mul_of_nonneg_right hgap (sq_nonneg ‖J r‖)
  have hp : J u - Spectral.groundProjection s.basis (J u) = J r := hr.symm
  rw [hp, hnorm]
  rw [hnorm] at hh hb
  rw [hE] at hb
  nlinarith

theorem energy_ground_concentration_explicit (J : V →L[ℝ] H)
    (s : CompactSpectrum.OrderedData (resolvent J)) (hi : Function.Injective J)
    {γ : ℝ} (hγ : 0 < γ) (hgap : formValue J s 0 + γ ≤ formValue J s 1)
    {g : V} (hg : IsEigenfunction J (formValue J s 0) g) (u : V) :
    γ * ‖J u - (inner ℝ (J u) (J g) / ‖J g‖ ^ 2) • J g‖ ^ 2 ≤
      energy J u u - formValue J s 0 * ‖J u‖ ^ 2 := by
  have hh := energy_ground_concentration J s hi hgap u
  rwa [groundProjection_formula J s (by linarith) hg] at hh

end HotSpots.Variational
