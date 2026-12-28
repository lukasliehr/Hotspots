import HotSpots.Spectrum.Forms.FormSpectralClassification

/-! One-dimensional form eigenspaces make the complete ordered list strict. -/

noncomputable section
set_option autoImplicit false

namespace HotSpots.Variational

variable {V H : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

theorem formValue_strictMono_of_simple (J : V →L[ℝ] H)
    (s : CompactSpectrum.OrderedData (resolvent J))
    (hsimple : ∀ μ : ℝ, ∀ u v : V, IsEigenfunction J μ u → IsEigenfunction J μ v →
      ∃ r : ℝ, v = r • u) : StrictMono (formValue J s) := by
  intro i j hij
  apply lt_of_le_of_ne (formValue_monotone J s hij.le)
  intro heq
  have hu := formVector_eigen J s i
  have hv : IsEigenfunction J (formValue J s i) (formVector J s j) := by
    rw [heq]
    exact formVector_eigen J s j
  obtain ⟨r, hr⟩ := hsimple _ _ _ hu hv
  have hs : s.basis j = r • s.basis i := by
    have h := congrArg J hr
    simpa only [map_smul, formVector_scalar] using h
  have hi : inner ℝ (s.basis i) (s.basis j) = 0 := s.basis.orthonormal.inner_eq_zero hij.ne
  rw [hs, real_inner_smul_right, real_inner_self_eq_norm_sq,
    s.basis.orthonormal.1 i, one_pow, mul_one] at hi
  exact s.basis.orthonormal.ne_zero j (by rw [hs, hi, zero_smul])

end HotSpots.Variational
