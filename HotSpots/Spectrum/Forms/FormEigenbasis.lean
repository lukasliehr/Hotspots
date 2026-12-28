import HotSpots.Spectrum.Forms.OrderedCompactSpectrum

/-! # Lifting a resolvent eigenbasis to the actual form domain -/

noncomputable section
set_option autoImplicit false

namespace HotSpots.Variational

variable {V H ι : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace H] in
theorem eq_zero_of_basis_inner (e : HilbertBasis ι ℝ H) (f : H)
    (hf : ∀ i, inner ℝ f (e i) = 0) : f = 0 := by
  have hz : inner ℝ f f = 0 := by
    rw [← e.tsum_inner_mul_inner f f]
    simp only [hf, zero_mul, tsum_zero]
  exact inner_self_eq_zero.mp hz

variable (J : V →L[ℝ] H) (e : HilbertBasis ι ℝ H) (τ : ι → ℝ)
  (hp : ∀ i, 0 < τ i) (hT : ∀ i, resolvent J (e i) = τ i • e i)

def eigenLift (i : ι) : V := (τ i)⁻¹ • lift J (e i)

include hp hT in
theorem eigenLift_scalar (i : ι) : J (eigenLift J e τ i) = e i := by
  change J ((τ i)⁻¹ • lift J (e i)) = e i
  rw [map_smul]
  change (τ i)⁻¹ • resolvent J (e i) = e i
  rw [hT, smul_smul, inv_mul_cancel₀ (hp i).ne', one_smul]

include hp hT in
theorem eigenLift_isEigenfunction (i : ι) :
    IsEigenfunction J ((τ i)⁻¹ - 1) (eigenLift J e τ i) := by
  refine ⟨?_, ?_⟩
  · rw [eigenLift_scalar J e τ hp hT]
    exact e.orthonormal.ne_zero i
  · intro v
    rw [energy, eigenLift_scalar J e τ hp hT]
    change inner ℝ ((τ i)⁻¹ • lift J (e i)) v - inner ℝ (e i) (J v) = _
    rw [real_inner_smul_left, lift_variational]
    ring

def normalizedLift (i : ι) : V := (Real.sqrt (τ i))⁻¹ • lift J (e i)

theorem inner_normalizedLift (u : V) (i : ι) :
    inner ℝ u (normalizedLift J e τ i) =
      (Real.sqrt (τ i))⁻¹ * inner ℝ (J u) (e i) := by
  rw [normalizedLift, real_inner_smul_right, real_inner_comm (lift J (e i)) u,
    lift_variational, real_inner_comm (J u) (e i)]

include hp hT in
theorem normalizedLift_scalar (i : ι) :
    J (normalizedLift J e τ i) = Real.sqrt (τ i) • e i := by
  change J ((Real.sqrt (τ i))⁻¹ • lift J (e i)) = _
  rw [map_smul]
  change (Real.sqrt (τ i))⁻¹ • resolvent J (e i) = _
  rw [hT, smul_smul]
  congr 1
  calc
    _ = (Real.sqrt (τ i))⁻¹ * (Real.sqrt (τ i) * Real.sqrt (τ i)) := by
      rw [Real.mul_self_sqrt (hp i).le]
    _ = _ := by
      rw [← mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.mpr (hp i)).ne', one_mul]

include hp hT in
theorem normalizedLift_orthonormal : Orthonormal ℝ (normalizedLift J e τ) := by
  classical
  apply orthonormal_iff_ite.mpr
  intro i j
  rw [inner_normalizedLift, normalizedLift_scalar J e τ hp hT, real_inner_smul_left,
    orthonormal_iff_ite.mp e.orthonormal]
  split_ifs with hij
  · subst j
    rw [mul_one, inv_mul_cancel₀ (Real.sqrt_pos.mpr (hp i)).ne']
  · ring

include hp in
theorem normalizedLift_orthogonal_eq_bot (hi : Function.Injective J) :
    (Submodule.span ℝ (Set.range (normalizedLift J e τ)))ᗮ = ⊥ := by
  apply le_antisymm _ bot_le
  intro u hu
  change u = 0
  apply hi
  rw [map_zero]
  apply eq_zero_of_basis_inner e
  intro i
  have hz := hu (normalizedLift J e τ i) (Submodule.subset_span ⟨i, rfl⟩)
  rw [real_inner_comm, inner_normalizedLift] at hz
  exact (mul_eq_zero.mp hz).resolve_left (inv_ne_zero (Real.sqrt_pos.mpr (hp i)).ne')

def formBasis (hi : Function.Injective J) : HilbertBasis ι ℝ V :=
  HilbertBasis.mkOfOrthogonalEqBot (normalizedLift_orthonormal J e τ hp hT)
    (normalizedLift_orthogonal_eq_bot J e τ hp hi)

theorem formBasis_apply (hi : Function.Injective J) (i : ι) :
    formBasis J e τ hp hT hi i = normalizedLift J e τ i := by
  simp only [formBasis, HilbertBasis.coe_mkOfOrthogonalEqBot]

theorem formBasis_coefficient (hi : Function.Injective J) (u : V) (i : ι) :
    inner ℝ u (formBasis J e τ hp hT hi i) =
      (Real.sqrt (τ i))⁻¹ * inner ℝ (J u) (e i) := by
  rw [formBasis_apply, inner_normalizedLift]

include hp in
omit [CompleteSpace V] [CompleteSpace H] in
theorem coefficient_square (u : V) (i : ι) :
    ((Real.sqrt (τ i))⁻¹ * inner ℝ (J u) (e i)) ^ 2 =
      (τ i)⁻¹ * (inner ℝ (J u) (e i)) ^ 2 := by
  rw [mul_pow, inv_pow, Real.sq_sqrt (hp i).le]

include hp hT in
theorem form_parseval (hi : Function.Injective J) (u : V) :
    HasSum (fun i => (τ i)⁻¹ * (inner ℝ (J u) (e i)) ^ 2) (‖u‖ ^ 2) := by
  have h := (formBasis J e τ hp hT hi).hasSum_inner_mul_inner u u
  simp only [real_inner_comm u (formBasis J e τ hp hT hi _),
    ← pow_two, formBasis_coefficient, coefficient_square J e τ hp,
    real_inner_self_eq_norm_sq] at h
  exact h

omit [CompleteSpace V] [CompleteSpace H] in
theorem scalar_parseval (u : V) :
    HasSum (fun i => (inner ℝ (J u) (e i)) ^ 2) (‖J u‖ ^ 2) := by
  simpa only [real_inner_comm (J u) (e _), ← pow_two, real_inner_self_eq_norm_sq] using
    e.hasSum_inner_mul_inner (J u) (J u)

include hp hT in
theorem energy_parseval (hi : Function.Injective J) (u : V) :
    HasSum (fun i => ((τ i)⁻¹ - 1) * (inner ℝ (J u) (e i)) ^ 2) (energy J u u) := by
  have h := (form_parseval J e τ hp hT hi u).sub (scalar_parseval J e u)
  simpa only [energy, real_inner_self_eq_norm_sq, sub_mul, one_mul] using h

end HotSpots.Variational
