import HotSpots.Spectrum.Forms.FormMinMax

/-! Min–max comparison under a bijective linear change of form domain.
The scalar norm and energy may both change, so no mean-zero space is fixed. -/

noncomputable section
set_option autoImplicit false

namespace HotSpots.Variational

variable {V H V' H' : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [CompleteSpace V']
  [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [CompleteSpace H']

theorem formValue_le_of_subspace_bound (J : V →L[ℝ] H)
    (s : CompactSpectrum.OrderedData (resolvent J)) (hi : Function.Injective J)
    (n : ℕ) (S : Submodule ℝ V) (hd : Module.finrank ℝ S = n + 1) (C : ℝ)
    (hb : ∀ u ∈ S, energy J u u ≤ C * ‖J u‖ ^ 2) : formValue J s n ≤ C := by
  obtain ⟨u, huS, hu0, hu⟩ := minmax_lower_vector J s hi S n hd
  exact (mul_le_mul_iff_left₀ (scalar_norm_sq_pos J hi hu0)).mp (hu.trans (hb u huS))

theorem formValue_compare_upper (J : V →L[ℝ] H) (J' : V' →L[ℝ] H')
    (s : CompactSpectrum.OrderedData (resolvent J))
    (s' : CompactSpectrum.OrderedData (resolvent J'))
    (hi : Function.Injective J) (hi' : Function.Injective J') (hJ : ∀ n, 0 ≤ formValue J s n)
    (T : V ≃ₗ[ℝ] V') {m M : ℝ} (hm : 0 < m) (hM : 0 ≤ M)
    (hN : ∀ u : V, m * ‖J u‖ ^ 2 ≤ ‖J' (T u)‖ ^ 2)
    (hE : ∀ u : V, energy J' (T u) (T u) ≤ M * energy J u u) (n : ℕ) :
    formValue J' s' n ≤ (M / m) * formValue J s n := by
  obtain ⟨S, hd, hb⟩ := minmax_upper_subspace J s hi n
  apply formValue_le_of_subspace_bound J' s' hi' n (S.map T.toLinearMap)
    ((T.finrank_map_eq S).trans hd)
  intro v hv
  obtain ⟨u, huS, rfl⟩ := Submodule.mem_map.mp hv
  have hval : 0 ≤ formValue J s n := hJ n
  have hdiv : ‖J u‖ ^ 2 ≤ ‖J' (T u)‖ ^ 2 / m :=
    (le_div_iff₀ hm).mpr (by simpa only [mul_comm m] using hN u)
  calc
    energy J' (T u) (T u) ≤ M * energy J u u := hE u
    _ ≤ M * (formValue J s n * ‖J u‖ ^ 2) := mul_le_mul_of_nonneg_left (hb u huS) hM
    _ ≤ M * (formValue J s n * (‖J' (T u)‖ ^ 2 / m)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdiv hval) hM
    _ = (M / m) * formValue J s n * ‖J' (T u)‖ ^ 2 := by ring

theorem formValue_compare (J : V →L[ℝ] H) (J' : V' →L[ℝ] H')
    (s : CompactSpectrum.OrderedData (resolvent J))
    (s' : CompactSpectrum.OrderedData (resolvent J'))
    (hi : Function.Injective J) (hi' : Function.Injective J')
    (hJ : ∀ n, 0 ≤ formValue J s n) (hJ' : ∀ n, 0 ≤ formValue J' s' n)
    (T : V ≃ₗ[ℝ] V') {m M : ℝ} (hm : 0 < m) (hM : 0 < M)
    (hNlo : ∀ u : V, m * ‖J u‖ ^ 2 ≤ ‖J' (T u)‖ ^ 2)
    (hNhi : ∀ u : V, ‖J' (T u)‖ ^ 2 ≤ M * ‖J u‖ ^ 2)
    (hElo : ∀ u : V, m * energy J u u ≤ energy J' (T u) (T u))
    (hEhi : ∀ u : V, energy J' (T u) (T u) ≤ M * energy J u u) (n : ℕ) :
    (m / M) * formValue J s n ≤ formValue J' s' n ∧
      formValue J' s' n ≤ (M / m) * formValue J s n := by
  refine ⟨?_, formValue_compare_upper J J' s s' hi hi' hJ T hm hM.le hNlo hEhi n⟩
  have hn (v : V') : M⁻¹ * ‖J' v‖ ^ 2 ≤ ‖J (T.symm v)‖ ^ 2 := by
    have h := hNhi (T.symm v)
    rw [T.apply_symm_apply] at h
    exact (inv_mul_le_iff₀ hM).mpr h
  have he (v : V') : energy J (T.symm v) (T.symm v) ≤ m⁻¹ * energy J' v v := by
    have h := hElo (T.symm v)
    rw [T.apply_symm_apply] at h
    exact (le_inv_mul_iff₀ hm).mpr h
  have h := formValue_compare_upper J' J s' s hi' hi hJ' T.symm
    (inv_pos.mpr hM) (inv_nonneg.mpr hm.le) hn he n
  have hc : m⁻¹ / M⁻¹ = M / m := by field
  rw [hc] at h
  calc
    (m / M) * formValue J s n ≤ (m / M) * ((M / m) * formValue J' s' n) :=
      mul_le_mul_of_nonneg_left h (div_nonneg hm.le hM.le)
    _ = formValue J' s' n := by field_simp

end HotSpots.Variational
