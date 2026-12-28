import HotSpots.Ratio.WeakOrthogonalPullback
import HotSpots.Regularity.DifferenceQuotients.WeakPartial

/-! Orthogonal transport of a single actual distributional directional
derivative. No derivatives in other directions are presupposed. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ContDiff

namespace HotSpots
variable {d : ℕ} {D : Set (Space d)} {v : Space d} {f g : Space d → ℝ}

theorem HasWeakPartial.orthogonal_pullback (S : Space d ≃ₗᵢ[ℝ] Space d)
    (hf : HasWeakPartial D (S v) f g) :
    HasWeakPartial (S ⁻¹' D) v (fun x => f (S x)) (fun x => g (S x)) := by
  refine ⟨Orthogonal.memLp S hf.1, Orthogonal.memLp S hf.2.1, fun φ => ?_⟩
  have hsupport : tsupport (φ ∘ S.symm) ⊆ D := by
    intro y hy
    have h := φ.supported (tsupport_comp_subset_preimage φ S.symm.continuous hy)
    change S (S.symm y) ∈ D at h
    simpa only [S.apply_symm_apply] using h
  let ψ : Sobolev.Test D := ⟨φ ∘ S.symm,
    φ.smooth.comp S.symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff,
    φ.compact.comp_homeomorph S.symm.toHomeomorph, hsupport⟩
  have hl : (∫ x in S ⁻¹' D, f (S x) * fderiv ℝ φ x v) =
      ∫ y in D, f y * fderiv ℝ ψ y (S v) := by
    rw [← Orthogonal.integral S D (fun y => f y * fderiv ℝ ψ y (S v))]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      change f (S x) * fderiv ℝ φ x v = f (S x) * fderiv ℝ (φ ∘ S.symm) (S x) (S v)
      rw [Orthogonal.fderiv_comp_inverse S φ.smooth x v]
  have hr : (∫ x in S ⁻¹' D, g (S x) * φ x) = ∫ y in D, g y * ψ y := by
    rw [← Orthogonal.integral S D (fun y => g y * ψ y)]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by simp [ψ]
  rw [hl, hr]
  exact hf.2.2 ψ

end HotSpots
