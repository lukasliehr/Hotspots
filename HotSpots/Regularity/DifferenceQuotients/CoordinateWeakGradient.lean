import HotSpots.Regularity.DifferenceQuotients.WeakPartial
import HotSpots.Sobolev.Cylinder.DirectionalWeakTest

/-! The coordinate weak identities are exactly the original full gradient identity. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ContDiff

namespace HotSpots
variable {d : ℕ} {D : Set (Space d)} {f : Space d → ℝ} {G : Space d → Space d}

theorem hasH1Gradient_iff_weakPartials
    (hf : MemLp f 2 (volume.restrict D)) (hG : MemLp G 2 (volume.restrict D)) :
    HasH1Gradient D f G ↔ ∀ a : Fin d,
      HasWeakPartial D (EuclideanSpace.single a 1) f (fun x => inner ℝ (G x) (EuclideanSpace.single a 1)) := by
  classical
  constructor
  · intro h a
    exact h.weakPartial _
  · intro h
    refine ⟨hf, hG, ?_⟩
    intro φ hφ hcompact hs v
    let L := weakTestMap hf hG hφ hcompact
    have hzero : L = 0 := by
      apply (EuclideanSpace.basisFun (Fin d) ℝ).toBasis.ext
      intro a
      change L ((EuclideanSpace.basisFun (Fin d) ℝ) a) = 0
      rw [EuclideanSpace.basisFun_apply]
      exact add_eq_zero_iff_eq_neg.mpr ((h a).2.2 ⟨φ, hφ, hcompact, hs⟩)
    have hv : L v = 0 := by rw [hzero]; rfl
    exact add_eq_zero_iff_eq_neg.mp hv

end HotSpots
