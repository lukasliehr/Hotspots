import HotSpots.Core.Interval.SpectralHeatDecay
import HotSpots.Spectrum.Forms.FormSpectralClassification

/-! The first spectral projection expressed using any nonzero ground
eigenvector, when the next spectral value is strictly larger. -/

noncomputable section
set_option autoImplicit false

namespace HotSpots.Spectral

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem groundProjection_formula_of_fixed (b : HilbertBasis ℕ ℝ H) {u : H}
    (hu : u ≠ 0) (hp : groundProjection b u = u) (f : H) :
    groundProjection b f = (inner ℝ f u / ‖u‖ ^ 2) • u := by
  have hspan : u = inner ℝ u (b 0) • b 0 := hp.symm
  have hr : inner ℝ u (b 0) ≠ 0 := by
    intro hz
    exact hu (by rw [hspan, hz, zero_smul])
  nth_rw 1 [groundProjection]
  rw [hspan, real_inner_smul_right, norm_smul, b.orthonormal.1 0, mul_one,
    Real.norm_eq_abs, sq_abs, smul_smul]
  congr 1
  field_simp

end HotSpots.Spectral

namespace HotSpots.Variational

variable {V H : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

theorem groundProjection_eigenvector (J : V →L[ℝ] H)
    (s : CompactSpectrum.OrderedData (resolvent J))
    (hgap : formValue J s 0 < formValue J s 1) {u : V}
    (hu : IsEigenfunction J (formValue J s 0) u) : Spectral.groundProjection s.basis (J u) = J u := by
  apply Spectral.basis_ext s.basis
  intro n
  rw [Spectral.groundProjection_inner]
  by_cases hn : n = 0
  · subst n
    simp
  · rw [if_neg hn]
    have hlt : formValue J s 0 < formValue J s n :=
      hgap.trans_le (formValue_monotone J s (by omega))
    exact ((mul_eq_zero.mp (eigen_coefficient_identity J s hu n)).resolve_left
      (sub_ne_zero.mpr hlt.ne)).symm

theorem groundProjection_formula (J : V →L[ℝ] H)
    (s : CompactSpectrum.OrderedData (resolvent J))
    (hgap : formValue J s 0 < formValue J s 1) {u : V}
    (hu : IsEigenfunction J (formValue J s 0) u) (f : H) :
    Spectral.groundProjection s.basis f = (inner ℝ f (J u) / ‖J u‖ ^ 2) • J u :=
  Spectral.groundProjection_formula_of_fixed s.basis hu.1 (groundProjection_eigenvector J s hgap hu) f

end HotSpots.Variational
