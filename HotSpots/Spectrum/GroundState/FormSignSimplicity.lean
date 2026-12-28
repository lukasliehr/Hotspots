import HotSpots.Spectrum.GroundState.StrictSignInner
import HotSpots.Spectrum.Forms.FormEigenspaces

/-! Strict sign of each nonzero eigenfunction implies a one-dimensional eigenspace. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.Variational

section General

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem IsEigenfunction.neg {J : V →L[ℝ] H} {ν : ℝ} {u : V} (hu : IsEigenfunction J ν u) :
    IsEigenfunction J ν (-u) := by
  refine ⟨by simpa only [map_neg, neg_ne_zero] using hu.1, ?_⟩
  intro v
  have h := hu.2 v
  simp only [energy, map_neg, inner_neg_left] at h ⊢
  linarith

end General

theorem proportional_of_strict_sign {V α : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [MeasurableSpace α] {μ : Measure α} (J : V →L[ℝ] Lp ℝ 2 μ) (hi : Function.Injective J)
    (ν : ℝ)
    (hSign : ∀ w : V, IsEigenfunction J ν w →
      ((∀ᵐ x ∂μ, 0 < J w x) ∨ (∀ᵐ x ∂μ, J w x < 0)))
    (u v : V) (hu : IsEigenfunction J ν u) (hv : IsEigenfunction J ν v) :
    ∃ c : ℝ, v = c • u := by
  let c : ℝ := inner ℝ (J u) (J v) / ‖J u‖ ^ 2
  let z : V := v - c • u
  have hden : ‖J u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu.1)
  have horth : inner ℝ (J u) (J z) = 0 := by
    dsimp only [z, c]
    rw [map_sub, map_smul, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      div_mul_cancel₀ _ hden, sub_self]
  have hz : J z = 0 := by
    by_contra hzne
    have hmem : z ∈ formEigenspace J ν :=
      (formEigenspace J ν).sub_mem ((mem_formEigenspace J ν v).mpr hv.2)
        ((formEigenspace J ν).smul_mem c ((mem_formEigenspace J ν u).mpr hu.2))
    have hze : IsEigenfunction J ν z := ⟨hzne, (mem_formEigenspace J ν z).mp hmem⟩
    exact (OrderL2.inner_ne_zero_of_strict_sign (J u) (J z) (hSign u hu) (hSign z hze) hzne) horth
  refine ⟨c, ?_⟩
  exact sub_eq_zero.mp (hi (hz.trans (map_zero J).symm))

theorem exists_positive_simple {V α : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MeasurableSpace α] {μ : Measure α} (J : V →L[ℝ] Lp ℝ 2 μ) (ν : ℝ)
    (hpos : ∀ u : V, IsEigenfunction J ν u → (∀ᵐ x ∂μ, 0 ≤ J u x) →
      ∀ᵐ x ∂μ, 0 < J u x)
    (hsimple : ∀ u v : V, IsEigenfunction J ν u → IsEigenfunction J ν v → ∃ c : ℝ, v = c • u)
    (hex : ∃ u : V, IsEigenfunction J ν u ∧ (∀ᵐ x ∂μ, 0 ≤ J u x)) :
    ∃ h : V, IsEigenfunction J ν h ∧ (∀ᵐ x ∂μ, 0 < J h x) ∧
      ∀ v : V, IsEigenfunction J ν v → ∃ c : ℝ, v = c • h := by
  obtain ⟨h, hh, hp⟩ := hex
  exact ⟨h, hh, hpos h hh hp, fun v hv => hsimple h v hh hv⟩

end HotSpots.Variational
