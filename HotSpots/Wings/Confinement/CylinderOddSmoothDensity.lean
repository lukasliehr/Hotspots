import HotSpots.Sobolev.Cylinder.CylinderParityProjections
import HotSpots.Sobolev.Approximation.ConvexSmoothDensity

/-! Ambient smooth compact odd approximants in the actual weighted graph. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter
open scoped ContDiff Topology

namespace HotSpots.Cylinder
open WeightedSobolev

def oddSmooth (n : ℕ) (f : Space (n + 1) → ℝ) (z : Space (n + 1)) : ℝ :=
  (2 : ℝ)⁻¹ * (f z - f (reflection n z))

theorem oddSmooth_odd {n : ℕ} (f : Space (n + 1) → ℝ) (z : Space (n + 1)) :
    oddSmooth n f (reflection n z) = -oddSmooth n f z := by
  simp only [oddSmooth, reflection_involutive]
  ring

theorem oddSmooth_contDiff {n : ℕ} {f : Space (n + 1) → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (oddSmooth n f) :=
  contDiff_const.mul (hf.sub (hf.comp (reflection n).toContinuousLinearEquiv.toContinuousLinearMap.contDiff))

theorem oddSmooth_compact {n : ℕ} {f : Space (n + 1) → ℝ} (hf : HasCompactSupport f) :
    HasCompactSupport (oddSmooth n f) :=
  (hf.sub (hf.comp_homeomorph (reflection n).toHomeomorph)).mul_left

variable {n : ℕ} {A : ℝ} {B : Set (Space n)} (W : Weight (slab (-A) A B))
  (hsym : (fun z => W.density (reflection n z)) =ᵐ[volume.restrict (slab (-A) A B)] W.density)

theorem weightedOdd_scalar (u : graph W) :
    scalarMap W (weightedOdd W hsym u) =ᵐ[W.measure] oddSmooth n (scalarMap W u) := by
  change scalarMap W ((2 : ℝ)⁻¹ • (u - weightedGraphReflection W hsym u)) =ᵐ[W.measure] _
  rw [map_smul, map_sub]
  filter_upwards [Lp.coeFn_smul (2 : ℝ)⁻¹ (scalarMap W u - scalarMap W (weightedGraphReflection W hsym u)),
    Lp.coeFn_sub (scalarMap W u) (scalarMap W (weightedGraphReflection W hsym u)),
    weightedGraphReflection_scalar W hsym u] with z hsm hsub hr
  rw [hsm]
  change (2 : ℝ)⁻¹ * (scalarMap W u - scalarMap W (weightedGraphReflection W hsym u)) z = _
  rw [hsub, Pi.sub_apply, hr]
  rfl

theorem oddSmooth_graph (ho : IsOpen B) {f : Space (n + 1) → ℝ}
    (hf : ContDiff ℝ ∞ f) (hcompact : HasCompactSupport f) :
    ofHasH1Gradient W (hasH1Gradient_test (oddSmooth_contDiff hf) (oddSmooth_compact hcompact)) =
      weightedOdd W hsym (ofHasH1Gradient W (hasH1Gradient_test hf hcompact)) := by
  have hrep := scalar_ofHasH1Gradient W (hasH1Gradient_test (K := slab (-A) A B) hf hcompact)
  have hodd : scalarMap W (weightedOdd W hsym (ofHasH1Gradient W (hasH1Gradient_test hf hcompact)))
      =ᵐ[W.measure] oddSmooth n f := by
    filter_upwards [weightedOdd_scalar W hsym (ofHasH1Gradient W (hasH1Gradient_test hf hcompact)), hrep,
      (weighted_reflection_preserving W hsym).quasiMeasurePreserving.ae_eq hrep] with z hz hfz hfr
    change scalarMap W _ z = _ at hz
    rw [hz]
    change (2 : ℝ)⁻¹ * (scalarMap W _ z - scalarMap W _ (reflection n z)) = _
    simp only [Function.comp_apply] at hfr
    rw [hfz, hfr]
    rfl
  exact scalarMap_injective W (slab_open ho) (Lp.ext
    ((scalar_ofHasH1Gradient W (hasH1Gradient_test (oddSmooth_contDiff hf) (oddSmooth_compact hcompact))).trans hodd.symm))

theorem exists_odd_smooth_approximation (hA : 0 < A) (ho : IsOpen B) (hb : Bornology.IsBounded B)
    (hc : Convex ℝ B) (hn : B.Nonempty) (u : graph W) (hu : weightedGraphReflection W hsym u = -u) :
    ∃ (f : ℕ → Space (n + 1) → ℝ) (hf : ∀ j, ContDiff ℝ ∞ (f j)) (hcomp : ∀ j, HasCompactSupport (f j)),
      (∀ j z, f j (reflection n z) = -f j z) ∧
      Tendsto (fun j => ofHasH1Gradient W (hasH1Gradient_test (hf j) (hcomp j))) atTop (𝓝 u) := by
  obtain ⟨g, hg, hgs, ht⟩ := WeightedSobolev.exists_smooth_graph_approximation W
    (slab_open ho) (slab_bounded hb) (slab_convex hc) (slab_nonempty (neg_lt_self hA) hn) (hasH1Gradient W u)
  have huRep : ofHasH1Gradient W (hasH1Gradient W u) = u :=
    scalarMap_injective W (slab_open ho) (Lp.ext (scalar_ofHasH1Gradient W (hasH1Gradient W u)))
  rw [huRep] at ht
  have htOdd := ((weightedOdd W hsym).continuous.tendsto u).comp ht
  have hfix : weightedOdd W hsym u = u :=
    Involution.odd_of_negated (weightedGraphReflection W hsym).toContinuousLinearMap hu
  rw [hfix] at htOdd
  refine ⟨fun j => oddSmooth n (g j), fun j => oddSmooth_contDiff (hgs j).1,
    fun j => oddSmooth_compact (hgs j).2, fun j z => oddSmooth_odd (g j) z, ?_⟩
  apply htOdd.congr
  intro j
  have hgj : ofHasH1Gradient W (hg j) = ofHasH1Gradient W (hasH1Gradient_test (hgs j).1 (hgs j).2) :=
    scalarMap_injective W (slab_open ho) (Lp.ext ((scalar_ofHasH1Gradient W (hg j)).trans
      (scalar_ofHasH1Gradient W (hasH1Gradient_test (hgs j).1 (hgs j).2)).symm))
  exact (congrArg (weightedOdd W hsym) hgj).trans (oddSmooth_graph W hsym ho (hgs j).1 (hgs j).2).symm

end HotSpots.Cylinder
