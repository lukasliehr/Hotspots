import HotSpots.Foundations.StepResolvent

/-! Coercive shifted energy forms below a proved positive spectral lower bound. -/
noncomputable section
set_option autoImplicit false
namespace HotSpots.Variational
variable {V H : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

def subcriticalForm (J : V →L[ℝ] H) (μ : ℝ) : V →L[ℝ] V →L[ℝ] ℝ :=
  (innerSL ℝ).comp (ContinuousLinearMap.id ℝ V - (1 + μ) • J.adjoint.comp J)

theorem subcriticalForm_apply (J : V →L[ℝ] H) (μ : ℝ) (u v : V) :
    subcriticalForm J μ u v = energy J u v - μ * inner ℝ (J u) (J v) := by
  change inner ℝ (u - (1 + μ) • J.adjoint (J u)) v = _
  rw [inner_sub_left, real_inner_smul_left, J.adjoint_inner_left]
  unfold energy
  ring

theorem subcriticalForm_coercive (J : V →L[ℝ] H) {κ μ : ℝ}
    (hμ : 0 ≤ μ) (hgap : μ < κ)
    (hbound : ∀ u : V, κ * ‖J u‖ ^ 2 ≤ energy J u u) : IsCoercive (subcriticalForm J μ) := by
  have hden : 0 < 1 + κ := by linarith
  refine ⟨(κ - μ) / (1 + κ), div_pos (sub_pos.mpr hgap) hden, ?_⟩
  intro u
  rw [mul_assoc, ← pow_two]
  rw [subcriticalForm_apply, energy, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  rw [div_mul_eq_mul_div, div_le_iff₀ hden]
  have hb := hbound u
  rw [energy, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hb
  nlinarith [mul_nonneg (by linarith : 0 ≤ 1 + μ) (sub_nonneg.mpr hb)]

def subcriticalLift (J : V →L[ℝ] H) {κ μ : ℝ}
    (hμ : 0 ≤ μ) (hgap : μ < κ)
    (hbound : ∀ u : V, κ * ‖J u‖ ^ 2 ≤ energy J u u) : H →L[ℝ] V :=
  (subcriticalForm_coercive J hμ hgap hbound).continuousLinearEquivOfBilin.symm.toContinuousLinearMap.comp J.adjoint

theorem subcriticalLift_variational (J : V →L[ℝ] H) {κ μ : ℝ}
    (hμ : 0 ≤ μ) (hgap : μ < κ)
    (hbound : ∀ u : V, κ * ‖J u‖ ^ 2 ≤ energy J u u) (f : H) (v : V) :
    energy J (subcriticalLift J hμ hgap hbound f) v -
      μ * inner ℝ (J (subcriticalLift J hμ hgap hbound f)) (J v) = inner ℝ f (J v) := by
  have h := (subcriticalForm_coercive J hμ hgap hbound).continuousLinearEquivOfBilin_apply
    (subcriticalLift J hμ hgap hbound f) v
  have he : (subcriticalForm_coercive J hμ hgap hbound).continuousLinearEquivOfBilin
      (subcriticalLift J hμ hgap hbound f) = J.adjoint f :=
    (subcriticalForm_coercive J hμ hgap hbound).continuousLinearEquivOfBilin.apply_symm_apply _
  rw [he, J.adjoint_inner_left, subcriticalForm_apply] at h
  exact h.symm

theorem subcriticalLift_unique (J : V →L[ℝ] H) {κ μ : ℝ}
    (hμ : 0 ≤ μ) (hgap : μ < κ)
    (hbound : ∀ u : V, κ * ‖J u‖ ^ 2 ≤ energy J u u) (f : H) (u : V)
    (hu : ∀ v : V, energy J u v - μ * inner ℝ (J u) (J v) = inner ℝ f (J v)) :
    u = subcriticalLift J hμ hgap hbound f := by
  apply (subcriticalForm_coercive J hμ hgap hbound).continuousLinearEquivOfBilin.injective
  apply ext_inner_right ℝ
  intro v
  rw [(subcriticalForm_coercive J hμ hgap hbound).continuousLinearEquivOfBilin_apply,
    (subcriticalForm_coercive J hμ hgap hbound).continuousLinearEquivOfBilin_apply,
    subcriticalForm_apply, subcriticalForm_apply, hu, subcriticalLift_variational]

theorem subcriticalLift_scalar_norm_le (J : V →L[ℝ] H) {κ μ : ℝ}
    (hμ : 0 ≤ μ) (hgap : μ < κ)
    (hbound : ∀ u : V, κ * ‖J u‖ ^ 2 ≤ energy J u u) (f : H) :
    ‖J (subcriticalLift J hμ hgap hbound f)‖ ≤ ‖f‖ / (κ - μ) := by
  let u := subcriticalLift J hμ hgap hbound f
  have he := subcriticalLift_variational J hμ hgap hbound f u
  have hb := hbound u
  have hi := real_inner_le_norm f (J u)
  change energy J u u - μ * inner ℝ (J u) (J u) = inner ℝ f (J u) at he
  rw [real_inner_self_eq_norm_sq] at he
  apply (le_div_iff₀ (sub_pos.mpr hgap)).mpr
  by_cases hn : ‖J u‖ = 0
  · change ‖J u‖ * (κ - μ) ≤ ‖f‖
    rw [hn, zero_mul]
    exact norm_nonneg _
  · have hp : 0 < ‖J u‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hn)
    change ‖J u‖ * (κ - μ) ≤ ‖f‖
    apply (mul_le_mul_iff_right₀ hp).mp
    nlinarith

/-- Package the constructed operator with its checked specifications so that
specialization never needs to unfold its Lax-Milgram implementation. -/
def subcriticalData (J : V →L[ℝ] H) {κ μ : ℝ}
    (hμ : 0 ≤ μ) (hgap : μ < κ)
    (hbound : ∀ u : V, κ * ‖J u‖ ^ 2 ≤ energy J u u) :
    { L : H →L[ℝ] V //
      (∀ f v, energy J (L f) v - μ * inner ℝ (J (L f)) (J v) = inner ℝ f (J v)) ∧
      (∀ f u, (∀ v, energy J u v - μ * inner ℝ (J u) (J v) = inner ℝ f (J v)) → u = L f) ∧
      (∀ f, ‖J (L f)‖ ≤ ‖f‖ / (κ - μ)) } :=
  ⟨subcriticalLift J hμ hgap hbound, subcriticalLift_variational J hμ hgap hbound,
    subcriticalLift_unique J hμ hgap hbound, subcriticalLift_scalar_norm_le J hμ hgap hbound⟩

end HotSpots.Variational

