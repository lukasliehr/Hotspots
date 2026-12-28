import HotSpots.Regularity.BoundaryH2.InteriorSecondPartials
import HotSpots.Regularity.BoundaryH2.L2RawFiniteSum

/-! Assemble the interior Hessian from all coordinate quotient limits. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.InteriorPDE
open Rectangles L2Raw BoundaryEnergy
variable {n : ℕ} {r R : ℝ} {A : Coefficients n R}

def Solution.component (z : Solution A) (j : Fin (n + 1)) (x : Space (n + 1)) : ℝ :=
  inner ℝ (EuclideanSpace.single j 1) (z.Du x)

theorem Solution.first_partial (z : Solution A) (hrR : r ≤ R) (j : Fin (n + 1)) :
    HasWeakPartial (interiorBox n r) (EuclideanSpace.single j 1) z.u (z.component j) := by
  have hsub : interiorBox n r ⊆ interiorBox n R := box_subset (interiorLower_antitone hrR) (fun _ => hrR)
  apply ((z.weak.restrict hsub).weakPartial (EuclideanSpace.single j 1)).congr EventuallyEq.rfl
  exact Eventually.of_forall fun x => real_inner_comm _ _

theorem Solution.gradient_size_le (z : Solution A) :
    size (volume.restrict (interiorBox n R)) z.Du ≤ z.sourceSize := by
  have h₁ := size_nonneg (μ := volume.restrict (interiorBox n R)) z.f
  have h₂ := Finset.sum_nonneg (s := Finset.univ) (fun i _ => size_nonneg (μ := volume.restrict (interiorBox n R)) (z.DG i))
  unfold Solution.sourceSize
  linarith

theorem Solution.component_size_le (z : Solution A) (hrR : r ≤ R) (j : Fin (n + 1)) :
    size (volume.restrict (interiorBox n r)) (z.component j) ≤ z.sourceSize := by
  have hm : MemLp (z.component j) 2 (volume.restrict (interiorBox n R)) :=
    (innerSL ℝ (EuclideanSpace.single j 1)).comp_memLp' z.weak.2.1
  have hs := size_le_mul z.weak.2.1 hm zero_le_one (Eventually.of_forall fun x =>
    show ‖z.component j x‖ ≤ 1 * ‖z.Du x‖ from by
      simpa only [Solution.component, coordinate_norm_one] using! norm_inner_le_norm (𝕜 := ℝ) (EuclideanSpace.single j (1 : ℝ)) (z.Du x))
  rw [one_mul] at hs
  have hsub : interiorBox n r ⊆ interiorBox n R := box_subset (interiorLower_antitone hrR) (fun _ => hrR)
  exact (restrict_size_le hsub hm).trans (hs.trans z.gradient_size_le)

structure HessianData (z : Solution A) (r C : ℝ) where
  entry : Fin (n + 1) → Fin (n + 1) → Lp ℝ 2 (volume.restrict (interiorBox n r))
  weak : ∀ i j, HasWeakPartial (interiorBox n r) (EuclideanSpace.single i 1) (z.component j) (entry i j)
  norm_bound : ∀ i j, ‖entry i j‖ ≤ C * z.sourceSize

theorem Coefficients.exists_hessian (A : Coefficients n R) (hr : 0 < r) (hrR : r < R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : Solution A, Nonempty (HessianData z r C) := by
  classical
  obtain ⟨C, hC, h⟩ := A.all_partials hr hrR
  refine ⟨C, hC, ?_⟩
  intro z
  choose g hg hgn using h z
  exact ⟨⟨g, hg, hgn⟩⟩

end HotSpots.InteriorPDE
