import HotSpots.Barrel.HeatLift.ProductCylinderGeometry
import HotSpots.Regularity.BoundaryH2.L2RawPairingLimits

/-! Fubini assembly of the two full weak block identities in the original
ambient Euclidean coordinates. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.ProductCylinder
open Barrel
variable {k p : ℕ} {D : Set (Space k)} {B : Set (Space p)}

theorem integral_base {f : Space (k+p) → ℝ}
    (hf : Integrable f (volume.restrict (domain D B))) :
    (∫ z in domain D B, f z) = ∫ w in B, ∫ x in D, f (point k p (x,w)) := by
  rw [← (point_restrict D B).integral_comp
    (point k p).toHomeomorph.measurableEmbedding f]
  exact integral_prod_symm _ ((point_restrict D B).integrable_comp_of_integrable hf)

theorem integral_fiber {f : Space (k+p) → ℝ}
    (hf : Integrable f (volume.restrict (domain D B))) :
    (∫ z in domain D B, f z) = ∫ x in D, ∫ w in B, f (point k p (x,w)) := by
  rw [← (point_restrict D B).integral_comp
    (point k p).toHomeomorph.measurableEmbedding f]
  exact integral_prod _ ((point_restrict D B).integrable_comp_of_integrable hf)

theorem block_green_assembly
    {G Q : Space (k+p) → Space (k+p)} {a b : Space (k+p) → ℝ}
    (hG : MemLp G 2 (volume.restrict (domain D B)))
    (hQ : MemLp Q 2 (volume.restrict (domain D B)))
    (ha : Integrable a (volume.restrict (domain D B)))
    (hb : Integrable b (volume.restrict (domain D B)))
    (hbase : ∀ᵐ w ∂volume.restrict B,
      (∫ x in D, inner ℝ (baseMap k p (G (point k p (x,w))))
        (baseMap k p (Q (point k p (x,w))))) = ∫ x in D, a (point k p (x,w)))
    (hfiber : ∀ᵐ x ∂volume.restrict D,
      (∫ w in B, inner ℝ (fiberMap k p (G (point k p (x,w))))
        (fiberMap k p (Q (point k p (x,w))))) = ∫ w in B, b (point k p (x,w))) :
    (∫ z in domain D B, inner ℝ (G z) (Q z)) = ∫ z in domain D B, a z + b z := by
  have hiB : Integrable (fun z => inner ℝ (baseMap k p (G z)) (baseMap k p (Q z)))
      (volume.restrict (domain D B)) := L2Raw.integrable_inner ((baseMap k p).comp_memLp' hG)
    ((baseMap k p).comp_memLp' hQ)
  have hiF : Integrable (fun z => inner ℝ (fiberMap k p (G z)) (fiberMap k p (Q z)))
      (volume.restrict (domain D B)) := L2Raw.integrable_inner ((fiberMap k p).comp_memLp' hG)
    ((fiberMap k p).comp_memLp' hQ)
  have heB : (∫ z in domain D B, inner ℝ (baseMap k p (G z)) (baseMap k p (Q z))) =
      ∫ z in domain D B, a z := by
    rw [integral_base hiB,integral_base ha]
    exact integral_congr_ae hbase
  have heF : (∫ z in domain D B, inner ℝ (fiberMap k p (G z)) (fiberMap k p (Q z))) =
      ∫ z in domain D B, b z := by
    rw [integral_fiber hiF,integral_fiber hb]
    exact integral_congr_ae hfiber
  calc
    _ = ∫ z in domain D B,
        inner ℝ (baseMap k p (G z)) (baseMap k p (Q z)) +
        inner ℝ (fiberMap k p (G z)) (fiberMap k p (Q z)) := by
      apply integral_congr_ae
      exact Eventually.of_forall fun z => coordinates_inner k p (G z) (Q z)
    _ = _ := by rw [integral_add hiB hiF,heB,heF,integral_add ha hb]

end HotSpots.ProductCylinder
