import HotSpots.Sobolev.WeakGradient.WeightedMeasure

/-! A measure-preserving measurable embedding gives a genuine L2 isometry
equivalence, with a measurable inverse on its full-measure image. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.MeasureTransport

variable {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β] [Nonempty α]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {μ : Measure α} {ν : Measure β} {f : α → β}
  (hf : MeasurePreserving f μ ν) (he : MeasurableEmbedding f)

include hf he

theorem inverse_preserving : MeasurePreserving he.invFun ν μ := by
  refine ⟨he.measurable_invFun, ?_⟩
  rw [← hf.map_eq, Measure.map_map he.measurable_invFun hf.measurable]
  have hi : he.invFun ∘ f = id := funext he.leftInverse_invFun
  rw [hi, Measure.map_id]

theorem pullback_surjective : Function.Surjective (Lp.compMeasurePreservingₗᵢ ℝ f hf (E := E) (p := 2)) := by
  intro F
  let G := Lp.compMeasurePreserving he.invFun (inverse_preserving hf he) F
  refine ⟨G, ?_⟩
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving G hf,
    hf.quasiMeasurePreserving.ae (Lp.coeFn_compMeasurePreserving F (inverse_preserving hf he))] with x hx hy
  change G (f x) = F (he.invFun (f x)) at hy
  change Lp.compMeasurePreserving f hf G x = F x
  rw [hx, Function.comp_apply, hy, he.leftInverse_invFun]

def pullbackEquiv : Lp E 2 ν ≃ₗᵢ[ℝ] Lp E 2 μ :=
  LinearIsometryEquiv.ofSurjective (Lp.compMeasurePreservingₗᵢ ℝ f hf) (pullback_surjective hf he)

theorem pullbackEquiv_ae (F : Lp E 2 ν) : pullbackEquiv hf he F =ᵐ[μ] F ∘ f :=
  Lp.coeFn_compMeasurePreserving F hf

end HotSpots.MeasureTransport
