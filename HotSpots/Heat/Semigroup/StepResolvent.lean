import HotSpots.Spectrum.Forms.VariationalResolvent

/-! Positive-step resolvents for a concrete Hilbert form inclusion.
Coercivity is proved from the inclusion norm bound, and Lax-Milgram
constructs the actual bounded linear lift for every positive step. -/

noncomputable section
set_option autoImplicit false

namespace HotSpots.Variational

variable {V H : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

def stepForm (J : V →L[ℝ] H) (s : ℝ) : V →L[ℝ] V →L[ℝ] ℝ :=
  (innerSL ℝ).comp (s • ContinuousLinearMap.id ℝ V + (1 - s) • J.adjoint.comp J)

theorem stepForm_apply (J : V →L[ℝ] H) (s : ℝ) (u v : V) :
    stepForm J s u v = inner ℝ (J u) (J v) + s * energy J u v := by
  change inner ℝ (s • u + (1 - s) • J.adjoint (J u)) v = _
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, J.adjoint_inner_left]
  unfold energy
  ring

omit [CompleteSpace V] [CompleteSpace H] in
theorem inclusion_norm_le (J : V →L[ℝ] H) (hJ : ‖J‖ ≤ 1) (u : V) : ‖J u‖ ≤ ‖u‖ :=
  (J.le_opNorm u).trans ((mul_le_mul_of_nonneg_right hJ (norm_nonneg _)).trans_eq (one_mul _))

omit [CompleteSpace V] [CompleteSpace H] in
theorem energy_nonneg_of_inclusion (J : V →L[ℝ] H) (hJ : ‖J‖ ≤ 1) (u : V) :
    0 ≤ energy J u u := by
  rw [energy, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  exact sub_nonneg.mpr ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (inclusion_norm_le J hJ u))

theorem stepForm_coercive (J : V →L[ℝ] H) (hJ : ‖J‖ ≤ 1) {s : ℝ} (hs : 0 < s) :
    IsCoercive (stepForm J s) := by
  refine ⟨min 1 s, lt_min zero_lt_one hs, ?_⟩
  intro u
  rw [stepForm_apply, energy, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  have hnorm : ‖J u‖ ^ 2 ≤ ‖u‖ ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (inclusion_norm_le J hJ u)
  by_cases hs1 : s ≤ 1
  · rw [min_eq_right hs1]
    nlinarith [mul_nonneg (sub_nonneg.mpr hs1) (sq_nonneg ‖J u‖)]
  · have h1s : 1 ≤ s := le_of_not_ge hs1
    rw [min_eq_left h1s]
    nlinarith [mul_nonneg (sub_nonneg.mpr h1s) (sub_nonneg.mpr hnorm)]

def stepLift (J : V →L[ℝ] H) (hJ : ‖J‖ ≤ 1) (s : ℝ) (hs : 0 < s) : H →L[ℝ] V :=
  (stepForm_coercive J hJ hs).continuousLinearEquivOfBilin.symm.toContinuousLinearMap.comp J.adjoint

def stepResolvent (J : V →L[ℝ] H) (hJ : ‖J‖ ≤ 1) (s : ℝ) (hs : 0 < s) : H →L[ℝ] H :=
  J.comp (stepLift J hJ s hs)

theorem stepLift_variational (J : V →L[ℝ] H) (hJ : ‖J‖ ≤ 1) (s : ℝ) (hs : 0 < s)
    (f : H) (v : V) :
    inner ℝ (J (stepLift J hJ s hs f)) (J v) + s * energy J (stepLift J hJ s hs f) v =
      inner ℝ f (J v) := by
  have h := (stepForm_coercive J hJ hs).continuousLinearEquivOfBilin_apply
    (stepLift J hJ s hs f) v
  have he : (stepForm_coercive J hJ hs).continuousLinearEquivOfBilin (stepLift J hJ s hs f) =
      J.adjoint f := (stepForm_coercive J hJ hs).continuousLinearEquivOfBilin.apply_symm_apply _
  rw [he, J.adjoint_inner_left, stepForm_apply] at h
  exact h.symm

theorem stepLift_unique (J : V →L[ℝ] H) (hJ : ‖J‖ ≤ 1) (s : ℝ) (hs : 0 < s)
    (f : H) (u : V)
    (hu : ∀ v, inner ℝ (J u) (J v) + s * energy J u v = inner ℝ f (J v)) :
    u = stepLift J hJ s hs f := by
  apply (stepForm_coercive J hJ hs).continuousLinearEquivOfBilin.injective
  apply ext_inner_right ℝ
  intro v
  rw [(stepForm_coercive J hJ hs).continuousLinearEquivOfBilin_apply,
    (stepForm_coercive J hJ hs).continuousLinearEquivOfBilin_apply, stepForm_apply, stepForm_apply,
    hu, stepLift_variational]

theorem stepResolvent_norm_le (J : V →L[ℝ] H) (hJ : ‖J‖ ≤ 1) (s : ℝ) (hs : 0 < s) (f : H) :
    ‖stepResolvent J hJ s hs f‖ ≤ ‖f‖ := by
  let u := stepLift J hJ s hs f
  have he := stepLift_variational J hJ s hs f u
  change ‖J u‖ ≤ ‖f‖
  have hinner : ‖J u‖ ^ 2 ≤ inner ℝ f (J u) := by
    rw [← he, real_inner_self_eq_norm_sq]
    exact le_add_of_nonneg_right (mul_nonneg hs.le (energy_nonneg_of_inclusion J hJ u))
  have hbound := hinner.trans (real_inner_le_norm f (J u))
  nlinarith [norm_nonneg f, norm_nonneg (J u)]

theorem stepResolvent_norm_le_one (J : V →L[ℝ] H) (hJ : ‖J‖ ≤ 1) (s : ℝ) (hs : 0 < s) :
    ‖stepResolvent J hJ s hs‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro f
  simpa only [one_mul] using stepResolvent_norm_le J hJ s hs f

theorem stepResolvent_symmetric (J : V →L[ℝ] H) (hJ : ‖J‖ ≤ 1) (s : ℝ) (hs : 0 < s) :
    (stepResolvent J hJ s hs).IsSymmetric := by
  intro f g
  let u := stepLift J hJ s hs f
  let v := stepLift J hJ s hs g
  change inner ℝ (J u) g = inner ℝ f (J v)
  have he : energy J v u = energy J u v := by
    unfold energy
    rw [real_inner_comm v u, real_inner_comm (J v) (J u)]
  calc
    _ = inner ℝ g (J u) := real_inner_comm _ _
    _ = inner ℝ (J v) (J u) + s * energy J v u := (stepLift_variational J hJ s hs g u).symm
    _ = inner ℝ (J u) (J v) + s * energy J u v := by rw [he, real_inner_comm (J v) (J u)]
    _ = _ := stepLift_variational J hJ s hs f v

theorem stepResolvent_selfAdjoint (J : V →L[ℝ] H) (hJ : ‖J‖ ≤ 1) (s : ℝ) (hs : 0 < s) :
    IsSelfAdjoint (stepResolvent J hJ s hs) := (stepResolvent_symmetric J hJ s hs).isSelfAdjoint

theorem stepResolvent_eigenvector (J : V →L[ℝ] H) (hJ : ‖J‖ ≤ 1) (s : ℝ) (hs : 0 < s)
    {μ : ℝ} {u : V} (hu : IsEigenfunction J μ u) :
    stepResolvent J hJ s hs (J u) = (1 + s * μ)⁻¹ • J u := by
  have hμ : 0 ≤ μ := hu.eigenvalue_nonneg (energy_nonneg_of_inclusion J hJ u)
  have hden : 1 + s * μ ≠ 0 := by positivity
  have hform (v : V) : stepForm J s u v = (1 + s * μ) * inner ℝ (J u) (J v) := by
    rw [stepForm_apply, hu.2 v]
    ring
  have hl : (1 + s * μ)⁻¹ • u = stepLift J hJ s hs (J u) := by
    apply stepLift_unique
    intro v
    rw [← stepForm_apply, map_smul, smul_apply, smul_eq_mul, hform]
    rw [← mul_assoc, inv_mul_cancel₀ hden, one_mul]
  change J (stepLift J hJ s hs (J u)) = _
  rw [← hl, map_smul]

theorem stepResolvent_eigen_coefficient (J : V →L[ℝ] H) (hJ : ‖J‖ ≤ 1) (s : ℝ) (hs : 0 < s)
    {μ : ℝ} {u : V} (hu : IsEigenfunction J μ u) (f : H) :
    inner ℝ (stepResolvent J hJ s hs f) (J u) = (1 + s * μ)⁻¹ * inner ℝ f (J u) := by
  calc
    _ = inner ℝ f (stepResolvent J hJ s hs (J u)) := (stepResolvent_symmetric J hJ s hs) f (J u)
    _ = _ := by rw [stepResolvent_eigenvector J hJ s hs hu, real_inner_smul_right]

end HotSpots.Variational
