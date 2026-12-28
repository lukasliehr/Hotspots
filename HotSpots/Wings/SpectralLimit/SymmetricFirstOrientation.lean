import HotSpots.Wings.SpectralLimit.CylinderOddFirstGround
import HotSpots.Wings.SpectralLimit.ProbabilityEigenSigns

/-! Positive-half orientation for an odd first eigenfunction on a domain identified with a symmetric cylinder. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter

namespace HotSpots.Cylinder
open WeightedSobolev

theorem symmetric_first_oriented {n : ℕ} {A : ℝ} {B : Set (Space n)} (hA : 0 < A)
    (ho : IsOpen B) (hb : Bornology.IsBounded B) (hc : Convex ℝ B) (hn : B.Nonempty)
    {U : Set (Space (n + 1))} (hUeq : U = slab (-A) A B) (W : Weight U)
    [IsFiniteMeasure (volume.restrict U)] (hU : volume.restrict U ≠ 0)
    (hsym : (fun z => W.density (reflection n z)) =ᵐ[volume.restrict U] W.density)
    {lam : ℝ} (hfirst : ∀ ν : ℝ, 0 < ν → ∀ f : graph W, IsFormEigenfunction W ν f → lam ≤ ν)
    {F : graph W} (hF : IsFormEigenfunction W lam F)
    (hodd : (fun z => scalarMap W F (reflection n z)) =ᵐ[W.measure] (fun z => -scalarMap W F z)) :
    ∃ G : graph W, IsFormEigenfunction W lam G ∧
      (∫ z, scalarMap W G z ^ 2 ∂(W.normalize hU).measure) = 1 ∧
      (∀ᵐ z ∂volume.restrict (domain A B), 0 < scalarMap W G z) ∧
      (∀ᵐ z ∂volume.restrict (slab (-A) 0 B), scalarMap W G z < 0) := by
  subst U
  have hFo : weightedGraphReflection W hsym F = -F := by
    apply scalarMap_injective W (slab_open ho)
    rw [map_neg]
    exact Lp.ext ((weightedGraphReflection_scalar W hsym F).trans (hodd.trans (Lp.coeFn_neg (scalarMap W F)).symm))
  obtain ⟨_, G, hG, _, hp, hm⟩ := odd_first_ground_exists hA ho hb hc hn W hsym hfirst hF hFo
  exact ⟨probabilityNormalizeEigen W G, probabilityNormalizeEigen_eigen W hU hG,
    probabilityNormalizeEigen_unit W hU hG,
    probabilityNormalizeEigen_positive W hU hG
      (slab_mono (a := 0) (b := A) (c := -A) (e := A) (neg_nonpos.mpr hA.le) le_rfl) hp,
    probabilityNormalizeEigen_negative W hU hG
      (slab_mono (a := -A) (b := 0) (c := -A) (e := A) le_rfl hA.le) hm⟩

end HotSpots.Cylinder
