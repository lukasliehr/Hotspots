import HotSpots.Sobolev.Cylinder.CylinderReflection
import HotSpots.Ratio.SobolevOrthogonal
import HotSpots.Sobolev.Cylinder.SobolevRestriction
import HotSpots.Sobolev.Cylinder.InvolutivePullback

/-! The full symmetric cylinder graph has an involutive isometric
reflection preserving both scalar inner products and gradient energy. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.Cylinder

variable {n : ℕ}

def graphReflection (A : ℝ) (B : Set (Space n)) :
    Sobolev.graph (slab (-A) A B) →ₗᵢ[ℝ] Sobolev.graph (slab (-A) A B) :=
  Sobolev.orthogonalTo (reflection n) _ _ (reflection_symmetric_slab A B)

theorem reflection_preserving (A : ℝ) (B : Set (Space n)) :
    MeasurePreserving (reflection n) (volume.restrict (slab (-A) A B)) (volume.restrict (slab (-A) A B)) := by
  simpa only [reflection_symmetric_slab] using Orthogonal.preserving (reflection n) (slab (-A) A B)

theorem graphReflection_scalar (A : ℝ) (B : Set (Space n)) (u : Sobolev.graph (slab (-A) A B)) :
    Sobolev.scalarMap (slab (-A) A B) (graphReflection A B u) =ᵐ[volume.restrict (slab (-A) A B)]
      (fun z => Sobolev.scalarMap (slab (-A) A B) u (reflection n z)) :=
  Sobolev.orthogonalTo_scalar (reflection n) _ _ (reflection_symmetric_slab A B) u

theorem graphReflection_gradient (A : ℝ) (B : Set (Space n)) (u : Sobolev.graph (slab (-A) A B)) :
    Sobolev.gradientMap (slab (-A) A B) (graphReflection A B u) =ᵐ[volume.restrict (slab (-A) A B)]
      (fun z => reflection n (Sobolev.gradientMap (slab (-A) A B) u (reflection n z))) := by
  simpa only [reflection_symm, graphReflection] using
    Sobolev.orthogonalTo_gradient (reflection n) _ _ (reflection_symmetric_slab A B) u

theorem graphReflection_involutive (A : ℝ) (B : Set (Space n)) (u : Sobolev.graph (slab (-A) A B)) :
    graphReflection A B (graphReflection A B u) = u := by
  apply Sobolev.graph_ext
  · apply Lp.ext
    exact InvolutivePullback.twice_ae (reflection_preserving A B) (reflection_involutive n)
      id (fun _ => rfl) (graphReflection_scalar A B u)
      (graphReflection_scalar A B (graphReflection A B u))
  · apply Lp.ext
    exact InvolutivePullback.twice_ae (reflection_preserving A B) (reflection_involutive n)
      (reflection n) (reflection_involutive n) (graphReflection_gradient A B u)
      (graphReflection_gradient A B (graphReflection A B u))

theorem graphReflection_energy (A : ℝ) (B : Set (Space n)) (u v : Sobolev.graph (slab (-A) A B)) :
    Sobolev.energy (graphReflection A B u) (graphReflection A B v) = Sobolev.energy u v :=
  Sobolev.orthogonalTo_energy (reflection n) _ _ (reflection_symmetric_slab A B) u v

theorem graphReflection_scalar_inner (A : ℝ) (B : Set (Space n)) (u v : Sobolev.graph (slab (-A) A B)) :
    inner ℝ (Sobolev.scalarMap (slab (-A) A B) (graphReflection A B u))
      (Sobolev.scalarMap (slab (-A) A B) (graphReflection A B v)) =
      inner ℝ (Sobolev.scalarMap (slab (-A) A B) u) (Sobolev.scalarMap (slab (-A) A B) v) :=
  Sobolev.orthogonalTo_scalar_inner (reflection n) _ _ (reflection_symmetric_slab A B) u v

end HotSpots.Cylinder
