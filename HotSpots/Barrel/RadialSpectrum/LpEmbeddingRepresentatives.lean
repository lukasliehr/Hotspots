import HotSpots.Barrel.Angular.LpEmbeddingEquivalence

/-! Representative and integral formulas for both directions of the
actual L2 equivalence associated with a measure-preserving embedding. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.MeasureTransport

variable {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β] [Nonempty α]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {μ : Measure α} {ν : Measure β} {f : α → β}
  (hf : MeasurePreserving f μ ν) (he : MeasurableEmbedding f)

theorem pullbackEquiv_of_representative (F : Lp E 2 ν) {g : β → E} (hF : F =ᵐ[ν] g) :
    pullbackEquiv hf he F =ᵐ[μ] g ∘ f :=
  (pullbackEquiv_ae hf he F).trans (hf.quasiMeasurePreserving.ae_eq hF)

theorem pullbackEquiv_symm_of_representative (F : Lp E 2 μ) {g : β → E}
    (hF : F =ᵐ[μ] g ∘ f) : (pullbackEquiv hf he).symm F =ᵐ[ν] g := by
  have hg : MemLp g 2 ν := by
    rw [← hf.map_eq]
    exact he.memLp_map_measure_iff.mpr ((Lp.memLp F).ae_eq hF)
  have hG : pullbackEquiv hf he (hg.toLp g) = F := by
    apply Lp.ext
    exact (pullbackEquiv_of_representative hf he _ hg.coeFn_toLp).trans hF.symm
  rw [← hG, (pullbackEquiv hf he).symm_apply_apply]
  exact hg.coeFn_toLp

theorem pullbackEquiv_integral (F : Lp E 2 ν) :
    (∫ x, pullbackEquiv hf he F x ∂μ) = ∫ y, F y ∂ν := by
  rw [integral_congr_ae (pullbackEquiv_ae hf he F)]
  exact hf.integral_comp he F

theorem pullbackEquiv_symm_integral (F : Lp E 2 μ) :
    (∫ y, (pullbackEquiv hf he).symm F y ∂ν) = ∫ x, F x ∂μ := by
  have h := pullbackEquiv_integral hf he ((pullbackEquiv hf he).symm F)
  rw [(pullbackEquiv hf he).apply_symm_apply] at h
  exact h.symm

end HotSpots.MeasureTransport
