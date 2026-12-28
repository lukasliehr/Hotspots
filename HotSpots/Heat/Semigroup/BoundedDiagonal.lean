import HotSpots.Spectrum.Forms.FormEigenbasis

/-! # Bounded real multipliers in a Hilbert basis -/

noncomputable section
set_option autoImplicit false

namespace HotSpots.Spectral

variable {ι : Type*} (a : ι → ℝ) (C : ℝ) (hC : 0 ≤ C) (ha : ∀ i, |a i| ≤ C)

def lpMultiply (f : lp (fun _ : ι => ℝ) 2) : lp (fun _ : ι => ℝ) 2 :=
  ⟨fun i => a i * f i, ((lp.memℓp f).norm.const_mul C).mono (fun i => by
    rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (ha i) (norm_nonneg _))⟩

theorem lpMultiply_apply (f : lp (fun _ : ι => ℝ) 2) (i : ι) :
    lpMultiply a C ha f i = a i * f i := rfl

include hC in
theorem lpMultiply_norm_le (f : lp (fun _ : ι => ℝ) 2) :
    ‖lpMultiply a C ha f‖ ≤ C * ‖f‖ := by
  have h : ‖lpMultiply a C ha f‖ ≤ ‖C • f‖ := by
    apply lp.norm_mono (by norm_num : (2 : ENNReal) ≠ 0)
    intro i
    simp only [lpMultiply_apply, norm_mul, Real.norm_eq_abs, lp.coeFn_smul, Pi.smul_apply,
      norm_smul, Real.norm_eq_abs, abs_of_nonneg hC]
    exact mul_le_mul_of_nonneg_right (ha i) (abs_nonneg _)
  simpa only [norm_smul, Real.norm_eq_abs, abs_of_nonneg hC] using h

def lpMultiplier : lp (fun _ : ι => ℝ) 2 →L[ℝ] lp (fun _ : ι => ℝ) 2 :=
  ({ toFun := lpMultiply a C ha
     map_add' := by
       intro f g
       apply lp.ext
       funext i
       simp only [lpMultiply_apply, lp.coeFn_add, Pi.add_apply, mul_add]
     map_smul' := by
       intro c f
       apply lp.ext
       funext i
       simp only [lpMultiply_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
       ring } : lp (fun _ : ι => ℝ) 2 →ₗ[ℝ] lp (fun _ : ι => ℝ) 2).mkContinuous C
    (lpMultiply_norm_le a C hC ha)

theorem lpMultiplier_apply (f : lp (fun _ : ι => ℝ) 2) (i : ι) :
    lpMultiplier a C hC ha f i = a i * f i := rfl

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def diagonal (b : HilbertBasis ι ℝ H) : H →L[ℝ] H :=
  b.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((lpMultiplier a C hC ha).comp b.repr.toContinuousLinearEquiv.toContinuousLinearMap)

theorem diagonal_repr (b : HilbertBasis ι ℝ H) (f : H) (i : ι) :
    b.repr (diagonal a C hC ha b f) i = a i * b.repr f i := by
  change b.repr (b.repr.symm (lpMultiplier a C hC ha (b.repr f))) i = _
  rw [b.repr.apply_symm_apply, lpMultiplier_apply]

theorem diagonal_inner (b : HilbertBasis ι ℝ H) (f : H) (i : ι) :
    inner ℝ (diagonal a C hC ha b f) (b i) = a i * inner ℝ f (b i) := by
  have h := diagonal_repr a C hC ha b f i
  simpa only [b.repr_apply_apply, real_inner_comm (diagonal a C hC ha b f) (b i),
    real_inner_comm f (b i)] using h

theorem diagonal_norm_le (b : HilbertBasis ι ℝ H) (f : H) :
    ‖diagonal a C hC ha b f‖ ≤ C * ‖f‖ := by
  change ‖b.repr.symm (lpMultiply a C ha (b.repr f))‖ ≤ _
  rw [b.repr.symm.norm_map]
  simpa only [b.repr.norm_map] using lpMultiply_norm_le a C hC ha (b.repr f)

theorem diagonal_opNorm_le (b : HilbertBasis ι ℝ H) : ‖diagonal a C hC ha b‖ ≤ C :=
  ContinuousLinearMap.opNorm_le_bound _ hC (diagonal_norm_le a C hC ha b)

theorem diagonal_basis (b : HilbertBasis ι ℝ H) (j : ι) :
    diagonal a C hC ha b (b j) = a j • b j := by
  classical
  apply b.repr.injective
  apply lp.ext
  funext i
  rw [diagonal_repr, map_smul]
  simp only [b.repr_self, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.coeFn_single]
  by_cases hij : j = i
  · subst i
    simp
  · simp [hij]

theorem diagonal_selfAdjoint [CompleteSpace H] (b : HilbertBasis ι ℝ H) : IsSelfAdjoint (diagonal a C hC ha b) := by
  have hs : (diagonal a C hC ha b).IsSymmetric := by
    intro f g
    change inner ℝ (diagonal a C hC ha b f) g = inner ℝ f (diagonal a C hC ha b g)
    rw [← b.repr.inner_map_map (diagonal a C hC ha b f) g,
      ← b.repr.inner_map_map f (diagonal a C hC ha b g), lp.inner_eq_tsum, lp.inner_eq_tsum]
    apply tsum_congr
    intro i
    rw [diagonal_repr, diagonal_repr]
    simp [RCLike.inner_apply, mul_comm, mul_left_comm, mul_assoc]
  exact hs.isSelfAdjoint

theorem diagonal_hasSum (b : HilbertBasis ι ℝ H) (f : H) :
    HasSum (fun i => (a i * inner ℝ f (b i)) • b i) (diagonal a C hC ha b f) := by
  have h := b.hasSum_repr (diagonal a C hC ha b f)
  have hc (i : ι) : b.repr (diagonal a C hC ha b f) i = a i * inner ℝ f (b i) := by
    rw [diagonal_repr, b.repr_apply_apply, real_inner_comm f (b i)]
  simpa only [hc] using h

end HotSpots.Spectral
