import HotSpots.Spectrum.Forms.FormSpectralClassification

/-! A nonzero form vector attaining a global Rayleigh lower bound is a weak
eigenvector. This is used for the absolute value of the mixed ground state. -/

noncomputable section
set_option autoImplicit false

namespace HotSpots.Variational

variable {V H : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem eigenfunction_of_attains_lower_bound (J : V →L[ℝ] H) (μ : ℝ) (u : V)
    (hu : J u ≠ 0) (hmin : ∀ v : V, μ * ‖J v‖ ^ 2 ≤ energy J v v)
    (heq : energy J u u = μ * ‖J u‖ ^ 2) : IsEigenfunction J μ u := by
  refine ⟨hu, ?_⟩
  intro v
  have hpoly (t : ℝ) :
      0 ≤ (energy J v v - μ * inner ℝ (J v) (J v)) * (t * t) +
        (2 * (energy J u v - μ * inner ℝ (J u) (J v))) * t + 0 := by
    have h := hmin (u + t • v)
    rw [← real_inner_self_eq_norm_sq] at h heq
    simp only [energy, map_add, map_smul, inner_add_left, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_comm v u,
      real_inner_comm (J v) (J u)] at h heq ⊢
    nlinarith
  have hdisc := discrim_le_zero hpoly
  simp only [discrim, mul_zero, sub_zero] at hdisc
  nlinarith [sq_nonneg (energy J u v - μ * inner ℝ (J u) (J v))]

theorem eigenfunction_of_equal_energy_norm (J : V →L[ℝ] H) (μ : ℝ) (u v : V)
    (hu : IsEigenfunction J μ u) (hmin : ∀ z : V, μ * ‖J z‖ ^ 2 ≤ energy J z z)
    (he : energy J v v = energy J u u) (hn : ‖J v‖ ^ 2 = ‖J u‖ ^ 2) :
    IsEigenfunction J μ v := by
  have hv : J v ≠ 0 := by
    intro hz
    rw [hz, norm_zero, zero_pow (by decide)] at hn
    exact hu.1 (norm_eq_zero.mp (sq_eq_zero_iff.mp hn.symm))
  apply eigenfunction_of_attains_lower_bound J μ v hv hmin
  rw [he, hn, ← real_inner_self_eq_norm_sq]
  exact hu.2 u

theorem energy_ge_ground [CompleteSpace V] [CompleteSpace H]
    (J : V →L[ℝ] H) (s : CompactSpectrum.OrderedData (resolvent J))
    (hi : Function.Injective J) (u : V) :
    formValue J s 0 * ‖J u‖ ^ 2 ≤ energy J u u :=
  energy_ge_of_coefficients_zero J s hi 0 u (fun _ h => (Nat.not_lt_zero _ h).elim)

end HotSpots.Variational
