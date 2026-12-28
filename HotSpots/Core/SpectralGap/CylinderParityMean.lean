import HotSpots.Core.SpectralGap.WeightedGraphMean
import HotSpots.Core.SpectralGap.InvolutionMean
import HotSpots.Sobolev.Cylinder.CylinderParityProjections
import HotSpots.Sobolev.Cylinder.CylinderWeightedExtensions
import HotSpots.Sobolev.Cylinder.CylinderWeightNormalization

/-! Mean preservation and zero mean for the actual weighted cylinder
parities, and mean preservation by the separately normalized even extension. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.Cylinder

open WeightedSobolev

variable {n : ℕ} {A : ℝ} {B : Set (Space n)} (W : Weight (slab (-A) A B))
  (hsym : (fun z => W.density (reflection n z)) =ᵐ[volume.restrict (slab (-A) A B)] W.density)
  [IsFiniteMeasure (volume.restrict (slab (-A) A B))]

theorem weightedGraphReflection_mean (u : graph W) : meanMap W (weightedGraphReflection W hsym u) = meanMap W u := by
  rw [meanMap_apply, meanMap_apply]
  apply (FiniteMean.mean_congr W.measure (weightedGraphReflection_scalar W hsym u)).trans
  unfold FiniteMean.mean
  rw [(weighted_reflection_preserving W hsym).integral_comp
    (reflection n).toHomeomorph.measurableEmbedding (scalarMap W u)]

theorem weightedEven_mean (u : graph W) : meanMap W (weightedEven W hsym u) = meanMap W u :=
  Involution.mean_even (weightedGraphReflection W hsym).toContinuousLinearMap (meanMap W)
    (weightedGraphReflection_mean W hsym) u

theorem weightedOdd_mean (u : graph W) : meanMap W (weightedOdd W hsym u) = 0 :=
  Involution.mean_odd (weightedGraphReflection W hsym).toContinuousLinearMap (meanMap W)
    (weightedGraphReflection_mean W hsym) u

theorem weighted_odd_mean (u : graph W) (hu : weightedGraphReflection W hsym u = -u) : meanMap W u = 0 :=
  Involution.mean_of_odd (weightedGraphReflection W hsym).toContinuousLinearMap (meanMap W)
    (weightedGraphReflection_mean W hsym) u hu

variable (hA : 0 < A) (ho : IsOpen B) (hb : Bornology.IsBounded B) (hc : Convex ℝ B) (hn : B.Nonempty)
  [IsFiniteMeasure (volume.restrict (domain A B))]
  (hfull : volume.restrict (slab (-A) A B) ≠ 0)
  (hhalf : volume.restrict (domain A B) ≠ 0)

include hsym in
theorem normalizedEvenExtension_mean (u : graph ((positiveWeight hA W).normalize hhalf)) :
    meanMap (W.normalize hfull)
      (weightedEvenExtension hA ho hb hc hn ((positiveWeight hA W).normalize hhalf) (W.normalize hfull) u) =
        meanMap ((positiveWeight hA W).normalize hhalf) u := by
  let v := toBaseGraph ((positiveWeight hA W).normalize hhalf) u
  calc
    _ = ∫ z, Sobolev.scalarMap _ (evenExtension hA ho hb hc hn v) z ∂(W.normalize hfull).measure :=
      (meanMap_probability (W.normalize hfull) _).trans (integral_scalar_fromBase (W.normalize hfull) _)
    _ = ∫ z, Sobolev.scalarMap _ v z ∂((positiveWeight hA W).normalize hhalf).measure := by
      apply normalized_integral_of_half_representatives hA W hsym hfull hhalf ho
      · exact (W.memLp_iff.mpr (Lp.memLp (Sobolev.scalarMap _ (evenExtension hA ho hb hc hn v)))).integrable (by norm_num)
      · exact evenExtension_scalar_left hA ho hb hc hn v
      · exact evenExtension_scalar_right hA ho hb hc hn v
    _ = _ := (integral_scalar_toBase ((positiveWeight hA W).normalize hhalf) u).trans
      (meanMap_probability ((positiveWeight hA W).normalize hhalf) u).symm

end HotSpots.Cylinder
