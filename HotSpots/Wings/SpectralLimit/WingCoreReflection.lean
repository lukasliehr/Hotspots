import HotSpots.Wings.SpectralLimit.WingCoreRestriction
import HotSpots.Wings.Confinement.WingReflection
import HotSpots.Sobolev.Cylinder.CylinderWeightedReflection

/-! Reflection commutes with actual core restriction, and acts continuously on core scalar L2. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter Metric
open scoped NNReal Topology

namespace HotSpots.Cylinder
open WeightedSobolev

variable {n : ℕ} {A : ℝ} {B : Set (Space n)} (V : Weight (slab (-A) A B))
  (hsym : (fun z => V.density (reflection n z)) =ᵐ[volume.restrict (slab (-A) A B)] V.density)

def scalarReflection : ScalarL2 V →ₗᵢ[ℝ] ScalarL2 V :=
  Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := 2) ℝ (reflection n) (weighted_reflection_preserving V hsym)

theorem scalarReflection_graph (f : graph V) :
    scalarReflection V hsym (scalarMap V f) = scalarMap V (weightedGraphReflection V hsym f) := by
  apply Lp.ext
  exact (Lp.coeFn_compMeasurePreserving (scalarMap V f) (weighted_reflection_preserving V hsym)).trans
    (weightedGraphReflection_scalar V hsym f).symm

end HotSpots.Cylinder

namespace HotSpots.Wing
open Cylinder WeightedSobolev

variable {n : ℕ} {c m : ℝ} (hc : 0 ≤ c) (hm : 0 < m)
  (hM : ∀ y : Space n, ‖y‖ ≤ 3 * Real.sqrt n → 4 * excessSum c y ≤ m ^ 2)
  (hn : 0 < n) {E : Space (n + 1) → ℝ} {K : ℝ≥0} (hE : LipschitzWith K E)
  (he : ∀ z, E (reflection n z) = E z)
  (V : Weight (CorePotential.core n))
  (hsym : (fun z => V.density (reflection n z)) =ᵐ[volume.restrict (CorePotential.core n)] V.density)

theorem coreRestriction_reflect (ell : ℝ) (F : graph (weight hc hm hM hn hE ell)) :
    coreRestriction hc hm hM hn hE V ell (reflectGraph hc hm hM hn hE he ell F) =
      weightedGraphReflection V hsym (coreRestriction hc hm hM hn hE V ell F) := by
  let W := weight hc hm hM hn hE ell
  have h1 := (restrictTo_scalar W V (core_subset_domain hm) (reflectGraph hc hm hM hn hE he ell F)).trans
    (V.ae_iff.mpr (ae_restrict_of_ae_restrict_of_subset (core_subset_domain hm)
      (W.ae_iff.mp (reflectGraph_scalar hc hm hM hn hE he ell F))))
  have h2 := (weightedGraphReflection_scalar V hsym (coreRestriction hc hm hM hn hE V ell F)).trans
    ((weighted_reflection_preserving V hsym).quasiMeasurePreserving.ae_eq (restrictTo_scalar W V (core_subset_domain hm) F))
  exact scalarMap_injective V (slab_open isOpen_ball) (Lp.ext (h1.trans h2.symm))

theorem core_even_limit (e : ℕ → ℝ) (F : ∀ j, graph (weight hc hm hM hn hE (e j)))
    (hFe : ∀ j, reflectGraph hc hm hM hn hE he (e j) (F j) = F j)
    {f : ScalarL2 V}
    (hf : Tendsto (fun j => scalarMap V (coreRestriction hc hm hM hn hE V (e j) (F j))) atTop (𝓝 f)) :
    scalarReflection V hsym f = f := by
  have ht := (scalarReflection V hsym).continuous.continuousAt.tendsto.comp hf
  have heach (j : ℕ) : scalarReflection V hsym (scalarMap V (coreRestriction hc hm hM hn hE V (e j) (F j))) =
      scalarMap V (coreRestriction hc hm hM hn hE V (e j) (F j)) := by
    exact (scalarReflection_graph V hsym (coreRestriction hc hm hM hn hE V (e j) (F j))).trans
      (congrArg (scalarMap V) ((coreRestriction_reflect hc hm hM hn hE he V hsym (e j) (F j)).symm.trans
        (congrArg (coreRestriction hc hm hM hn hE V (e j)) (hFe j))))
  have ht' : Tendsto (fun j => scalarMap V (coreRestriction hc hm hM hn hE V (e j) (F j))) atTop
      (𝓝 (scalarReflection V hsym f)) := ht.congr (fun j => heach j)
  exact tendsto_nhds_unique (a := scalarReflection V hsym f) (b := f) ht' hf

end HotSpots.Wing
