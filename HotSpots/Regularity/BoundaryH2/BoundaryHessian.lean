import HotSpots.Regularity.BoundaryH2.BoundaryNormalNorm

/-! Every Hessian coordinate is an actual L2 weak derivative, including
the pure normal coordinate and the one-dimensional case. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.BoundaryPDE
open Rectangles L2Raw
variable {n : ℕ} {r R : ℝ} {A : Coefficients n R}

structure HessianData (z : Solution A) (r C : ℝ) where
  entry : Fin (n + 1) → Fin (n + 1) → Lp ℝ 2 (volume.restrict (halfBox n r))
  weak : ∀ i j, HasWeakPartial (halfBox n r) (EuclideanSpace.single i 1) (z.component j) (entry i j)
  norm_bound : ∀ i j, ‖entry i j‖ ≤ C * z.sourceSize

theorem Coefficients.exists_hessian (A : Coefficients n R) (hr : 0 < r) (hrR : r < R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : Solution A, Nonempty (HessianData z r C) := by
  classical
  obtain ⟨K, hK, hm⟩ := A.exists_mixedData hr hrR
  refine ⟨K + A.normalConstant K, add_nonneg hK (A.normalConstant_nonneg hK), ?_⟩
  intro z
  obtain ⟨H⟩ := hm z
  have hn := H.normalDerivative_weak hr hrR.le
  let N := hn.2.1.toLp H.normalDerivative
  let T := fun i j => if i = Fin.last n ∧ j = Fin.last n then N else H.entry i j
  refine ⟨⟨T, ?_, ?_⟩⟩
  · intro i j
    by_cases hij : i = Fin.last n ∧ j = Fin.last n
    · rcases hij with ⟨rfl, rfl⟩
      dsimp only [T]
      rw [if_pos ⟨rfl, rfl⟩]
      exact hn.congr EventuallyEq.rfl hn.2.1.coeFn_toLp.symm
    · dsimp only [T]
      rw [if_neg hij]
      exact H.weak i j (not_and_or.mp hij)
  · intro i j
    have hp := mul_nonneg (A.normalConstant_nonneg hK) z.sourceSize_nonneg
    have hk := mul_nonneg hK z.sourceSize_nonneg
    by_cases hij : i = Fin.last n ∧ j = Fin.last n
    · dsimp only [T]
      rw [if_pos hij]
      have hb := H.normalDerivative_size_le hr hrR.le
      have he : ‖N‖ = size (volume.restrict (halfBox n r)) H.normalDerivative := (size_eq_norm hn.2.1).symm
      rw [he]
      nlinarith only [hb, hk]
    · dsimp only [T]
      rw [if_neg hij]
      have hb := H.norm_bound i j
      nlinarith only [hb, hp]

end HotSpots.BoundaryPDE
