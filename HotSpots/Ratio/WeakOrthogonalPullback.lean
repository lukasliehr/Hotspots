import HotSpots.Sobolev.Approximation.WeakAffinePullback
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! Orthogonal changes of variables preserve the original weak-gradient
identity, with the inverse orthogonal map acting on the gradient. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ContDiff

namespace HotSpots.Orthogonal

variable {d : ℕ}

theorem preserving (S : Space d ≃ₗᵢ[ℝ] Space d) (K : Set (Space d)) :
    MeasurePreserving S (volume.restrict (S ⁻¹' K)) (volume.restrict K) := by
  refine ⟨S.continuous.measurable, ?_⟩
  have h := S.toMeasurableEquiv.restrict_map volume K
  change (Measure.map S volume).restrict K = Measure.map S (volume.restrict (S ⁻¹' K)) at h
  rw [← h, S.measurePreserving.map_eq]

theorem integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Space d ≃ₗᵢ[ℝ] Space d) (K : Set (Space d)) (f : Space d → E) :
    (∫ x in S ⁻¹' K, f (S x)) = ∫ x in K, f x :=
  (preserving S K).integral_comp S.toHomeomorph.measurableEmbedding f

theorem memLp {E : Type*} [NormedAddCommGroup E] (S : Space d ≃ₗᵢ[ℝ] Space d)
    {K : Set (Space d)} {f : Space d → E} (hf : MemLp f 2 (volume.restrict K)) :
    MemLp (fun x => f (S x)) 2 (volume.restrict (S ⁻¹' K)) :=
  hf.comp_measurePreserving (preserving S K)

theorem congr_ae {E : Type*} (S : Space d ≃ₗᵢ[ℝ] Space d) {K : Set (Space d)}
    {f g : Space d → E} (he : f =ᵐ[volume.restrict K] g) :
    (fun x => f (S x)) =ᵐ[volume.restrict (S ⁻¹' K)] (fun x => g (S x)) :=
  (preserving S K).quasiMeasurePreserving.ae_eq he

theorem fderiv_comp_inverse (S : Space d ≃ₗᵢ[ℝ] Space d) {φ : Space d → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (x v : Space d) :
    fderiv ℝ (φ ∘ S.symm) (S x) (S v) = fderiv ℝ φ x v := by
  change fderiv ℝ (φ ∘ S.symm.toContinuousLinearEquiv.toContinuousLinearMap) (S x) (S v) = _
  rw [fderiv_comp (S x) (hφ.differentiable (by norm_num)).differentiableAt
    S.symm.toContinuousLinearEquiv.toContinuousLinearMap.differentiableAt,
    S.symm.toContinuousLinearEquiv.toContinuousLinearMap.fderiv]
  simp

theorem inverse_inner (S : Space d ≃ₗᵢ[ℝ] Space d) (u v : Space d) :
    inner ℝ (S.symm u) v = inner ℝ u (S v) := by
  rw [← S.inner_map_map (S.symm u) v, S.apply_symm_apply]

end HotSpots.Orthogonal

namespace HotSpots

theorem HasH1Gradient.orthogonal_pullback {d : ℕ} {K : Set (Space d)}
    {f : Space d → ℝ} {G : Space d → Space d} (hf : HasH1Gradient K f G)
    (S : Space d ≃ₗᵢ[ℝ] Space d) :
    HasH1Gradient (S ⁻¹' K) (fun x => f (S x)) (fun x => S.symm (G (S x))) := by
  refine ⟨Orthogonal.memLp S hf.1,
    S.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp_memLp' (Orthogonal.memLp S hf.2.1), ?_⟩
  intro φ hφ hcφ hsφ v
  let ψ := φ ∘ S.symm
  have hs : ContDiff ℝ ∞ ψ := hφ.comp S.symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff
  have hc : HasCompactSupport ψ := hcφ.comp_homeomorph S.symm.toHomeomorph
  have hψ : tsupport ψ ⊆ K := by
    intro y hy
    have h := hsφ (tsupport_comp_subset_preimage φ S.symm.continuous hy)
    change S (S.symm y) ∈ K at h
    simpa only [S.apply_symm_apply] using h
  have hleft : (∫ x in S ⁻¹' K, f (S x) * fderiv ℝ φ x v) =
      ∫ y in K, f y * fderiv ℝ ψ y (S v) := by
    rw [← Orthogonal.integral S K (fun y => f y * fderiv ℝ ψ y (S v))]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      dsimp only
      rw [show fderiv ℝ ψ (S x) (S v) = fderiv ℝ φ x v from
        Orthogonal.fderiv_comp_inverse S hφ x v]
  have hright : (∫ x in S ⁻¹' K, inner ℝ (S.symm (G (S x))) v * φ x) =
      ∫ y in K, inner ℝ (G y) (S v) * ψ y := by
    rw [← Orthogonal.integral S K (fun y => inner ℝ (G y) (S v) * ψ y)]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      simp only [Orthogonal.inverse_inner, ψ, Function.comp_apply, S.symm_apply_apply]
  rw [hleft, hright]
  exact hf.2.2 ψ hs hc hψ (S v)

end HotSpots
