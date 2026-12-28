import HotSpots.Regularity.DifferenceQuotients.WeakOrderRecursion
import HotSpots.Regularity.DifferenceQuotients.FirstWeakArray

/-! The first derivatives of a finite-order scalar reconstruct its actual
original weak gradient, retaining the lower-order property of every component. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.WeakArray
variable {d m : ℕ} {D : Set (Space d)}

theorem exists_gradient (ho : IsOpen D) {f : WeakPartial.Scalar D} (hf : HasOrder D (m + 1) f) :
    ∃ (G : Sobolev.VectorL2 D) (g : Fin d → WeakPartial.Scalar D),
      HasH1Gradient D f G ∧
      (∀ a, HasOrder D m (g a)) ∧
      (∀ a, (fun x => inner ℝ (G x) (EuclideanSpace.single a 1)) =ᵐ[volume.restrict D] g a) := by
  choose g hg hord using (hasOrder_succ_iff ho f).mp hf
  let G := L2Coordinates.reconstruct (volume.restrict D) (EuclideanSpace.basisFun (Fin d) ℝ) g
  have hcoord (a : Fin d) :
      (fun x => inner ℝ (G x) (EuclideanSpace.single a 1)) =ᵐ[volume.restrict D] g a := by
    simpa only [G, EuclideanSpace.basisFun_apply, real_inner_comm] using!
      L2Coordinates.reconstruct_coordinate_ae (volume.restrict D) (EuclideanSpace.basisFun (Fin d) ℝ) g a
  refine ⟨G, g, ?_, hord, hcoord⟩
  apply (hasH1Gradient_iff_weakPartials (Lp.memLp f) (Lp.memLp G)).mpr
  exact fun a => (hg a).congr EventuallyEq.rfl (hcoord a).symm

end HotSpots.WeakArray
