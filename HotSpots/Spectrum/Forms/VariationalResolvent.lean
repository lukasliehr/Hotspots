import HotSpots.Definitions

/-!
# Variational resolvents for actual Hilbert form inclusions

This construction applies to a proved complete form space and its concrete
scalar inclusion. Compactness and density remain explicit hypotheses until
proved for the domain under consideration. It is reusable for the weighted
Neumann graph and its closed mixed-boundary subspaces.
-/

noncomputable section
set_option autoImplicit false

namespace HotSpots.Variational

variable {V H : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

def lift (J : V →L[ℝ] H) : H →L[ℝ] V := J.adjoint
def resolvent (J : V →L[ℝ] H) : H →L[ℝ] H := J.comp (lift J)

def energy (J : V →L[ℝ] H) (u v : V) : ℝ := inner ℝ u v - inner ℝ (J u) (J v)

theorem lift_variational (J : V →L[ℝ] H) (f : H) (v : V) :
    inner ℝ (lift J f) v = inner ℝ f (J v) := J.adjoint_inner_left v f

theorem lift_unique (J : V →L[ℝ] H) (f : H) (u : V)
    (hu : ∀ v, inner ℝ u v = inner ℝ f (J v)) : u = lift J f := by
  apply ext_inner_right ℝ
  intro v
  rw [hu, lift_variational]

theorem resolvent_inner (J : V →L[ℝ] H) (f g : H) :
    inner ℝ (resolvent J f) g = inner ℝ (lift J f) (lift J g) :=
  (J.adjoint_inner_right (lift J f) g).symm

theorem resolvent_symmetric (J : V →L[ℝ] H) : (resolvent J).IsSymmetric := by
  intro f g
  change inner ℝ (resolvent J f) g = inner ℝ f (resolvent J g)
  calc
    _ = inner ℝ (lift J f) (lift J g) := resolvent_inner J f g
    _ = inner ℝ (lift J g) (lift J f) := real_inner_comm _ _
    _ = inner ℝ (resolvent J g) f := (resolvent_inner J g f).symm
    _ = _ := real_inner_comm _ _

theorem resolvent_selfAdjoint (J : V →L[ℝ] H) : IsSelfAdjoint (resolvent J) :=
  (resolvent_symmetric J).isSelfAdjoint

theorem resolvent_nonneg (J : V →L[ℝ] H) (f : H) :
    0 ≤ inner ℝ (resolvent J f) f := by
  rw [resolvent_inner]
  exact real_inner_self_nonneg

theorem resolvent_norm_le_one (J : V →L[ℝ] H) (hJ : ‖J‖ ≤ 1) : ‖resolvent J‖ ≤ 1 := by
  apply (ContinuousLinearMap.opNorm_comp_le J (lift J)).trans
  have hL : ‖lift J‖ ≤ 1 := by simpa only [lift, LinearIsometryEquiv.norm_map] using hJ
  simpa using mul_le_mul hJ hL (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)

theorem lift_eq_zero (J : V →L[ℝ] H) (hJ : DenseRange J) (f : H)
    (hf : lift J f = 0) : f = 0 := by
  have hi (v : V) : inner ℝ f (J v) = 0 := by
    rw [← lift_variational, hf, inner_zero_left]
  have hz : inner ℝ f f = 0 :=
    hJ.induction_on (p := fun x : H => inner ℝ f x = 0) f
      (isClosed_eq (innerSL ℝ f).continuous continuous_const) hi
  exact inner_self_eq_zero.mp hz

theorem lift_injective (J : V →L[ℝ] H) (hJ : DenseRange J) : Function.Injective (lift J) := by
  intro f g h
  apply sub_eq_zero.mp
  apply lift_eq_zero J hJ
  rw [map_sub, h, sub_self]

theorem resolvent_injective (J : V →L[ℝ] H) (hJ : DenseRange J) :
    Function.Injective (resolvent J) :=
  J.self_comp_adjoint_injective_iff.mpr (lift_injective J hJ)

theorem denseRange_of_adjoint_injective (J : V →L[ℝ] H)
    (hJ : Function.Injective J.adjoint) : DenseRange J := by
  have hker : J.adjoint.ker = ⊥ := LinearMap.ker_eq_bot.mpr hJ
  have h := J.adjoint.orthogonal_ker
  rw [ContinuousLinearMap.adjoint_adjoint, hker] at h
  change Dense (J.range : Set H)
  exact Submodule.dense_iff_topologicalClosure_eq_top.mpr (by simpa using h.symm)

omit [CompleteSpace V] [CompleteSpace H] in
theorem subspace_inclusion_norm_le_one (J : V →L[ℝ] H) (hJ : ‖J‖ ≤ 1)
    (S : Submodule ℝ V) : ‖J.comp S.subtypeL‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro u
  change ‖J u.val‖ ≤ 1 * ‖u.val‖
  exact (J.le_opNorm u.val).trans (mul_le_mul_of_nonneg_right hJ (norm_nonneg _))

theorem subspace_inclusion_denseRange {ι : Type*} (J : V →L[ℝ] H) (test : ι → V)
    (hSep : ∀ f : H, (∀ i, inner ℝ f (J (test i)) = 0) → f = 0)
    (S : Submodule ℝ V) (hS : IsClosed (S : Set V)) (hTest : ∀ i, test i ∈ S) :
    DenseRange (J.comp S.subtypeL) := by
  let : CompleteSpace S := hS.completeSpace_coe
  let A := J.comp S.subtypeL
  have hz (f : H) (hf : A.adjoint f = 0) : f = 0 := by
    apply hSep
    intro i
    let v : S := ⟨test i, hTest i⟩
    change inner ℝ f (A v) = 0
    rw [← A.adjoint_inner_left, hf, inner_zero_left]
  apply denseRange_of_adjoint_injective A
  intro f g h
  apply sub_eq_zero.mp
  apply hz
  rw [map_sub, h, sub_self]

theorem resolvent_compact (J : V →L[ℝ] H) (hJ : IsCompactOperator J) :
    IsCompactOperator (resolvent J) := hJ.comp_clm (lift J)

def IsEigenfunction (J : V →L[ℝ] H) (μ : ℝ) (u : V) : Prop :=
  J u ≠ 0 ∧ ∀ v : V, energy J u v = μ * inner ℝ (J u) (J v)

theorem IsEigenfunction.resolvent_identity {J : V →L[ℝ] H} {μ : ℝ} {u : V}
    (hu : IsEigenfunction J μ u) : resolvent J ((1 + μ) • J u) = J u := by
  have hl : u = lift J ((1 + μ) • J u) := by
    apply lift_unique
    intro v
    calc
      inner ℝ u v = energy J u v + inner ℝ (J u) (J v) := by unfold energy; ring
      _ = μ * inner ℝ (J u) (J v) + inner ℝ (J u) (J v) := by rw [hu.2 v]
      _ = _ := by rw [real_inner_smul_left]; ring
  change J (lift J ((1 + μ) • J u)) = J u
  rw [← hl]

theorem IsEigenfunction.resolvent_eigenvector {J : V →L[ℝ] H} {μ : ℝ} {u : V}
    (hu : IsEigenfunction J μ u) (hμ : 1 + μ ≠ 0) :
    resolvent J (J u) = (1 + μ)⁻¹ • J u := by
  have h := hu.resolvent_identity
  rw [map_smul] at h
  have hi := congrArg (fun z : H => (1 + μ)⁻¹ • z) h
  simpa only [smul_smul, inv_mul_cancel₀ hμ, one_smul] using hi

/-- A positive resolvent eigenvector is lifted into the actual form domain. -/
theorem form_eigenfunction_of_resolvent {J : V →L[ℝ] H} {τ : ℝ} (hτ : τ ≠ 0)
    {f : H} (hf : f ≠ 0) (hTf : resolvent J f = τ • f) :
    ∃ u : V, J u = f ∧ IsEigenfunction J (τ⁻¹ - 1) u := by
  let u : V := τ⁻¹ • lift J f
  have hJu : J u = f := by
    change J (τ⁻¹ • lift J f) = f
    rw [map_smul]
    change τ⁻¹ • resolvent J f = f
    rw [hTf, smul_smul, inv_mul_cancel₀ hτ, one_smul]
  refine ⟨u, hJu, ⟨by rwa [hJu], ?_⟩⟩
  intro v
  rw [energy, hJu]
  change inner ℝ (τ⁻¹ • lift J f) v - inner ℝ f (J v) = _
  rw [real_inner_smul_left, lift_variational]
  ring

theorem resolvent_eigenvector_iff {J : V →L[ℝ] H} {τ : ℝ} (hτ : τ ≠ 0)
    {f : H} (hf : f ≠ 0) :
    resolvent J f = τ • f ↔ ∃ u : V, J u = f ∧ IsEigenfunction J (τ⁻¹ - 1) u := by
  constructor
  · exact form_eigenfunction_of_resolvent hτ hf
  · rintro ⟨u, rfl, hu⟩
    have hi : 1 + (τ⁻¹ - 1) = τ⁻¹ := by ring
    simpa only [hi, inv_inv] using
      hu.resolvent_eigenvector (by rw [hi]; exact inv_ne_zero hτ)

omit [CompleteSpace V] [CompleteSpace H] in
theorem IsEigenfunction.eigenvalue_nonneg {J : V →L[ℝ] H} {μ : ℝ} {u : V}
    (hu : IsEigenfunction J μ u) (hE : 0 ≤ energy J u u) : 0 ≤ μ := by
  have hp : 0 < inner ℝ (J u) (J u) := by
    rw [real_inner_self_eq_norm_sq]
    exact sq_pos_of_pos (norm_pos_iff.mpr hu.1)
  exact nonneg_of_mul_nonneg_left (hu.2 u ▸ hE) hp

theorem resolvent_eigenvalue_le_one (J : V →L[ℝ] H) (hJ : ‖J‖ ≤ 1)
    {τ : ℝ} {f : H} (hf : f ≠ 0) (hTf : resolvent J f = τ • f) : τ ≤ 1 := by
  have hb := (resolvent J).le_opNorm f
  rw [hTf, norm_smul, Real.norm_eq_abs] at hb
  have hτ : |τ| ≤ ‖resolvent J‖ :=
    (mul_le_mul_iff_left₀ (norm_pos_iff.mpr hf)).mp hb
  exact (le_abs_self τ).trans (hτ.trans (resolvent_norm_le_one J hJ))

/-- A single reusable construction of all the resolvent conclusions. -/
def HasResolvent (J : V →L[ℝ] H) : Prop :=
    ∃ (L : H →L[ℝ] V) (T : H →L[ℝ] H),
      T = J.comp L ∧
      (∀ f v, inner ℝ (L f) v = inner ℝ f (J v)) ∧
      (∀ f u, (∀ v, inner ℝ u v = inner ℝ f (J v)) → u = L f) ∧
      IsSelfAdjoint T ∧ Function.Injective T ∧
      (∀ f, 0 ≤ inner ℝ (T f) f) ∧ ‖T‖ ≤ 1 ∧
      (IsCompactOperator J → IsCompactOperator T) ∧
      (∀ (τ : ℝ) (f : H), 0 < τ → f ≠ 0 →
        (T f = τ • f ↔ ∃ u : V, J u = f ∧ IsEigenfunction J (τ⁻¹ - 1) u))

theorem exists_resolvent (J : V →L[ℝ] H) (hDense : DenseRange J) (hNorm : ‖J‖ ≤ 1) :
    HasResolvent J :=
  ⟨lift J, resolvent J, rfl, lift_variational J, lift_unique J,
    resolvent_selfAdjoint J, resolvent_injective J hDense, resolvent_nonneg J,
    resolvent_norm_le_one J hNorm, resolvent_compact J,
    fun _ _ hτ hf => resolvent_eigenvector_iff hτ.ne' hf⟩

theorem exists_subspace_resolvent {ι : Type*} (J : V →L[ℝ] H) (test : ι → V)
    (hNorm : ‖J‖ ≤ 1)
    (hSep : ∀ f : H, (∀ i, inner ℝ f (J (test i)) = 0) → f = 0)
    (S : Submodule ℝ V) (hS : IsClosed (S : Set V)) (hTest : ∀ i, test i ∈ S) :
    HasResolvent (J.comp S.subtypeL) := by
  let : CompleteSpace S := hS.completeSpace_coe
  exact exists_resolvent (J.comp S.subtypeL)
    (subspace_inclusion_denseRange J test hSep S hS hTest)
    (subspace_inclusion_norm_le_one J hNorm S)

end HotSpots.Variational
