import HotSpots.Foundations.SlabTransverseEigen
import HotSpots.Foundations.SpectralHeatIntertwining

/-! The actual transverse Neumann heat intertwines with axially constant slab data. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
open MeasureTheory Set Filter
open scoped NNReal
namespace HotSpots.SlabTransverse
open Cylinder WeightedSobolev
variable {n : ℕ} {a b : ℝ} {B : Set (Space n)}
  (hab : a < b) (ho : IsOpen B) (hb : Bornology.IsBounded B)
  (hc : Convex ℝ B) (hn : B.Nonempty) (hnDim : 0 < n)
local notation "V" => OrdinaryNeumann.weight B
local notation "W" => weight hab B
local notation "HP" => neumannHeat W (Nat.succ_pos n) (slab_open ho) (slab_bounded hb)
  (slab_convex hc) (slab_nonempty hab hn)

theorem heat_scalarLift (t : ℝ≥0) (f : ScalarL2 V) :
    scalarLift hab (neumannHeat V hnDim ho hb hc hn t f) = HP t (scalarLift hab f) := by
  let S := convexSpectrum V hnDim ho hb hc hn
  let T := (scalarLift hab (B := B)).toContinuousLinearMap
  have hd := smoothGraphDensity_convex V ho hb hc hn
  apply Spectral.heat_intertwining S.basis (Variational.formValue (scalarMap V) S)
    (Variational.formValue_nonneg (scalarMap V) S (scalarMap_norm_le_one V)) T (HP t) t
  intro i
  let u := Variational.formVector (scalarMap V) S i
  have hu := graphLift_eigen hab ho hb hc hn hd (Variational.formVector_eigen (scalarMap V) S i)
  have he := Variational.heatOperator_eigenvector (scalarMap W)
    (convexSpectrum W (Nat.succ_pos n) (slab_open ho) (slab_bounded hb)
      (slab_convex hc) (slab_nonempty hab hn)) (scalarMap_norm_le_one W) t hu
  simpa only [graphLift_scalar, Variational.formVector_scalar, T, neumannHeat, LinearIsometry.coe_toContinuousLinearMap] using he

local notation "U" => OrdinaryNeumann.weight (slab a b B)

def ordinaryScalarLift : ScalarL2 V →L[ℝ] ScalarL2 U :=
  ((W).changeL2 U).toContinuousLinearMap.comp (scalarLift hab).toContinuousLinearMap

theorem ordinaryScalarLift_ae (f : ScalarL2 V) :
    ordinaryScalarLift hab f =ᵐ[(U).measure] fun z => f (transverse n z) := by
  have h := (Lp.coeFn_compMeasurePreserving f (transverse_preserving hab B))
  exact ((W).changeL2_ae U (scalarLift hab f)).trans
    ((U).ae_iff.mpr ((W).ae_iff.mp h))

theorem ordinary_heat_scalarLift (t : ℝ≥0) (f : ScalarL2 V) :
    ordinaryScalarLift hab (neumannHeat V hnDim ho hb hc hn t f) =
      neumannHeat U (Nat.succ_pos n) (slab_open ho) (slab_bounded hb)
        (slab_convex hc) (slab_nonempty hab hn) t (ordinaryScalarLift hab f) := by
  apply ((U).changeL2 W).injective
  have hscale := neumannHeat_scale U (scale (a := a) (b := b)) (scale_pos hab)
    (Nat.succ_pos n) (slab_open ho) (slab_bounded hb) (slab_convex hc) (slab_nonempty hab hn)
    t (ordinaryScalarLift hab f)
  change (U).changeL2 W (neumannHeat U _ _ _ _ _ t (ordinaryScalarLift hab f)) =
    HP t ((U).changeL2 W (ordinaryScalarLift hab f)) at hscale
  rw [hscale]
  change (U).changeL2 W ((W).changeL2 U (scalarLift hab (neumannHeat V hnDim ho hb hc hn t f))) =
    HP t ((U).changeL2 W ((W).changeL2 U (scalarLift hab f)))
  rw [BoundedWeight.changeL2_inverse, BoundedWeight.changeL2_inverse]
  exact heat_scalarLift hab ho hb hc hn hnDim t f

end HotSpots.SlabTransverse
