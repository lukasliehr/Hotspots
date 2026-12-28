import HotSpots.Regularity.BoundaryH2.WeakPartialReverse

/-! Symmetry of the actual weak Hessian follows from distributional
commutation and uniqueness, for any supplied H1 gradient coordinates. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.HasH1Gradient
variable {d : ℕ} {D : Set (Space d)} {f : Space d → ℝ} {G : Space d → Space d}
  {H : Fin d → Space d → Space d}

theorem gradient_symmetry (ho : IsOpen D) (hf : HasH1Gradient D f G)
    (hH : ∀ i, HasH1Gradient D (fun x => inner ℝ (EuclideanSpace.single i 1) (G x)) (H i)) (i j : Fin d) :
    (fun x => inner ℝ (H j x) (EuclideanSpace.single i 1)) =ᵐ[volume.restrict D]
      (fun x => inner ℝ (H i x) (EuclideanSpace.single j 1)) := by
  have hp (a : Fin d) : HasWeakPartial D (EuclideanSpace.single a 1) f
      (fun x => inner ℝ (EuclideanSpace.single a 1) (G x)) :=
    (hf.weakPartial (EuclideanSpace.single a 1)).congr EventuallyEq.rfl
      (Eventually.of_forall fun x => real_inner_comm _ _)
  exact ((hp i).reverse_mixed (hp j) ((hH j).weakPartial (EuclideanSpace.single i 1))).unique
    ((hH i).weakPartial (EuclideanSpace.single j 1)) ho

end HotSpots.HasH1Gradient
