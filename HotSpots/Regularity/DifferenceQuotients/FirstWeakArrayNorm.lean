import HotSpots.Regularity.DifferenceQuotients.FirstWeakArray
import HotSpots.Sobolev.Cylinder.SobolevNormFormula

/-! At order one, the finite-array norm is exactly the norm of the original
scalar/vector H1 graph, with no multiplicity or equivalence constant. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.WeakArray
variable {d : ℕ} {D : Set (Space d)}

theorem sum_one_words (F : Word d 1 → ℝ) :
    (∑ w : Word d 1, F w) = F (root d 1) + ∑ a : Fin d, F (first a) := by
  rw [Fintype.sum_sigma, Fin.sum_univ_two]
  congr 1
  · change (∑ w : Fin 0 → Fin d, F ⟨0, w⟩) = F (root d 1)
    letI : Unique (Fin 0 → Fin d) :=
      { default := Fin.elim0
        uniq := fun w => funext fun i => Fin.elim0 i }
    rw [Fintype.sum_unique]
    rfl
  · apply Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin d)) _ _
    intro w
    congr 1
    dsimp only [first, prepend, root]
    apply Sigma.ext (by rfl)
    apply heq_of_eq
    change w = Fin.cons (w 0) Fin.elim0
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    rfl

theorem one_norm_sq (u : graph D 1) :
    ‖u‖ ^ 2 = ‖scalarMap D 1 u‖ ^ 2 + ‖oneGradient u.val‖ ^ 2 := by
  rw [norm_sq, sum_one_words, oneGradient, L2Coordinates.reconstruct_norm_sq]
  rfl

theorem norm_eq_original (A : graph D 1) (u : Sobolev.graph D)
    (hs : Sobolev.scalarMap D u = scalarMap D 1 A)
    (hg : Sobolev.gradientMap D u = oneGradient A.val) : ‖A‖ = ‖u‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [one_norm_sq]
  change _ = ‖u.val‖ ^ 2
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change _ = ‖Sobolev.scalarMap D u‖ ^ 2 + ‖Sobolev.gradientMap D u‖ ^ 2
  rw [hs, hg]

end HotSpots.WeakArray
