import HotSpots.Foundations.SlabTransverseMeasure
import HotSpots.Foundations.SlabTransverseSections
import HotSpots.Foundations.ProductCylinderEigenidentity

/-! Axially constant transverse eigenvectors satisfy the full slab Neumann identity. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
open MeasureTheory Set Filter
open scoped NNReal ENNReal
namespace HotSpots.SlabTransverse
open Cylinder WeightedSobolev
variable {n : ℕ} {a b : ℝ} {B : Set (Space n)}
  (hab : a < b) (ho : IsOpen B) (hb : Bornology.IsBounded B)
  (hc : Convex ℝ B) (hn : B.Nonempty)
local notation "V" => OrdinaryNeumann.weight B
local notation "W" => weight hab B

def scalarLift : ScalarL2 V →ₗᵢ[ℝ] ScalarL2 W :=
  Lp.compMeasurePreservingₗᵢ ℝ (transverse n) (transverse_preserving hab B)

def graphLift (hd : SmoothGraphDensity V) : graph V →ₗᵢ[ℝ] graph W :=
  transverseGraphLift V W (transverse_preserving hab B) hd

theorem graphLift_scalar (hd : SmoothGraphDensity V) (u : graph V) :
    scalarMap W (graphLift hab hd u) = scalarLift hab (scalarMap V u) := by
  apply Lp.ext
  exact (transverseGraphLift_scalar V W (transverse_preserving hab B) hd u).trans
    (Lp.coeFn_compMeasurePreserving (scalarMap V u) (transverse_preserving hab B)).symm

include ho hb hc hn in
theorem graphLift_eigen (hd : SmoothGraphDensity V) {μ : ℝ} {u : graph V}
    (hu : Variational.IsEigenfunction (scalarMap V) μ u) :
    Variational.IsEigenfunction (scalarMap W) μ (graphLift hab hd u) := by
  refine ⟨?_, ?_⟩
  · rw [graphLift_scalar]
    exact (scalarLift hab).injective.ne (by simpa only [map_zero] using hu.1)
  · intro q
    rw [variational_energy, energy_integral, scalar_inner_integral]
    let P := graphLift hab hd u
    let F := fun z => inner ℝ (gradientMap W P z) (gradientMap W q z)
    let G := fun z => scalarMap W P z * scalarMap W q z
    let F' := fun z => inner ℝ (gradientMap V u (transverse n z))
      (transverse n (gradientMap W q z))
    let G' := fun z => scalarMap V u (transverse n z) * scalarMap W q z
    have heF : F =ᵐ[volume.restrict (slab a b B)] F' := by
      apply (W).ae_iff.mp
      filter_upwards [transverseGraphLift_gradient V W (transverse_preserving hab B) hd u] with z hz
      change gradientMap W P z = _ at hz
      dsimp only [F, F']
      rw [hz, real_inner_comm, inner_transverseLift, real_inner_comm]
    have heG : G =ᵐ[volume.restrict (slab a b B)] G' := by
      apply (W).ae_iff.mp
      filter_upwards [transverseGraphLift_scalar V W (transverse_preserving hab B) hd u] with z hz
      change scalarMap W P z = _ at hz
      dsimp only [G, G']
      rw [hz]
    have hF : IntegrableOn F (slab a b B) :=
      L2Raw.integrable_inner ((W).memLp_iff.mp (Lp.memLp (gradientMap W P)))
        ((W).memLp_iff.mp (Lp.memLp (gradientMap W q)))
    have hG : IntegrableOn G (slab a b B) := by
      simpa only [IntegrableOn, G, RCLike.inner_apply, conj_trivial] using
        L2Raw.integrable_inner ((W).memLp_iff.mp (Lp.memLp (scalarMap W q)))
          ((W).memLp_iff.mp (Lp.memLp (scalarMap W P)))
    have hF' := hF.congr heF
    have hG' := hG.congr heG
    have hsections := slab_weak_pair_transverse_sections hab ho hb hc hn (hasH1Gradient W q)
    have hraw : (∫ z in slab a b B, F z) = μ * ∫ z in slab a b B, G z := by
      rw [integral_congr_ae heF, integral_congr_ae heG]
      rw [← integral_point_slab a b B F', ← integral_point_slab a b B G']
      have hFp : Integrable (fun z => F' (point n z)) ((volume.restrict (Ioo a b)).prod (volume.restrict B)) := by
        simpa only [Function.comp_def] using (point_slab_restrict a b B).integrable_comp_of_integrable hF'
      have hGp : Integrable (fun z => G' (point n z)) ((volume.restrict (Ioo a b)).prod (volume.restrict B)) := by
        simpa only [Function.comp_def] using (point_slab_restrict a b B).integrable_comp_of_integrable hG'
      rw [integral_prod _ hFp, integral_prod _ hGp, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [hsections] with x hx
      have h := ProductCylinderWeight.transverse_form_section V hu hx
      simpa only [F', G', ProductCylinderWeight.cylinder_point_transverse, OrdinaryNeumann.weight,
        BoundedWeight.one_measure] using h
    change (∫ z, F z ∂(W).measure) = μ * ∫ z, G z ∂(W).measure
    rw [weight_measure, integral_smul_measure, integral_smul_measure, hraw]
    simp only [smul_eq_mul]
    ring

end HotSpots.SlabTransverse
