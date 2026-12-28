import HotSpots.Regularity.BoundaryH2.BoundaryMixedPartials
import HotSpots.Regularity.BoundaryH2.WeakPartialC1Norm

/-! A finite family of all known non-normal derivatives and the elementary
coordinate bounds used to recover the remaining normal derivative. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.BoundaryPDE
open Rectangles L2Raw BoundaryEnergy
variable {n : ℕ} {r R K : ℝ} {A : Coefficients n R}

structure MixedData (z : Solution A) (r K : ℝ) where
  entry : Fin (n + 1) → Fin (n + 1) → Lp ℝ 2 (volume.restrict (halfBox n r))
  weak : ∀ i j, (i ≠ Fin.last n ∨ j ≠ Fin.last n) →
    HasWeakPartial (halfBox n r) (EuclideanSpace.single i 1) (z.component j) (entry i j)
  norm_bound : ∀ i j, ‖entry i j‖ ≤ K * z.sourceSize

theorem Coefficients.exists_mixedData (A : Coefficients n R) (hr : 0 < r) (hrR : r < R) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z : Solution A, Nonempty (MixedData z r K) := by
  classical
  obtain ⟨K, hK, hp⟩ := A.mixed_partials hr hrR
  refine ⟨K, hK, ?_⟩
  intro z
  let H := fun i j => if hij : i ≠ Fin.last n ∨ j ≠ Fin.last n then (hp z i j hij).choose else 0
  refine ⟨⟨H, ?_, ?_⟩⟩
  · intro i j hij
    dsimp only [H]
    rw [dif_pos hij]
    exact (hp z i j hij).choose_spec.1
  · intro i j
    by_cases hij : i ≠ Fin.last n ∨ j ≠ Fin.last n
    · dsimp only [H]
      rw [dif_pos hij]
      exact (hp z i j hij).choose_spec.2
    · dsimp only [H]
      rw [dif_neg hij, norm_zero]
      exact mul_nonneg hK z.sourceSize_nonneg

theorem Solution.gradient_size_le (z : Solution A) :
    size (volume.restrict (halfBox n R)) z.Du ≤ z.sourceSize := by
  have h₁ := size_nonneg (μ := volume.restrict (halfBox n R)) z.f
  have h₂ := Finset.sum_nonneg (s := Finset.univ) (fun i _ => size_nonneg (μ := volume.restrict (halfBox n R)) (z.DG i))
  unfold Solution.sourceSize
  linarith

theorem Solution.sourceGradient_size_le (z : Solution A) (j : Fin (n + 1)) :
    size (volume.restrict (halfBox n R)) (z.DG j) ≤ z.sourceSize := by
  have hs := Finset.single_le_sum (s := Finset.univ)
    (f := fun i => size (volume.restrict (halfBox n R)) (z.DG i))
    (fun i _ => size_nonneg _) (Finset.mem_univ j)
  have h₁ := size_nonneg (μ := volume.restrict (halfBox n R)) z.f
  have h₂ := size_nonneg (μ := volume.restrict (halfBox n R)) z.Du
  unfold Solution.sourceSize
  linarith

theorem Solution.scalarSource_size_le (z : Solution A) (hrR : r ≤ R) :
    size (volume.restrict (halfBox n r)) z.f ≤ z.sourceSize := by
  have h₁ := size_nonneg (μ := volume.restrict (halfBox n R)) z.Du
  have h₂ := Finset.sum_nonneg (s := Finset.univ) (fun i _ => size_nonneg (μ := volume.restrict (halfBox n R)) (z.DG i))
  have hsub : halfBox n r ⊆ halfBox n R := box_subset (halfLower_antitone hrR) (fun _ => hrR)
  have he := restrict_size_le hsub z.source
  unfold Solution.sourceSize
  linarith

theorem Solution.component_size_le (z : Solution A) (hrR : r ≤ R) (j : Fin (n + 1)) :
    size (volume.restrict (halfBox n r)) (z.component j) ≤ z.sourceSize := by
  have hm : MemLp (z.component j) 2 (volume.restrict (halfBox n R)) :=
    (innerSL ℝ (EuclideanSpace.single j 1)).comp_memLp' z.weak.2.1
  have hs := size_le_mul z.weak.2.1 hm zero_le_one (Eventually.of_forall fun x =>
    show ‖z.component j x‖ ≤ 1 * ‖z.Du x‖ from by
      simpa only [Solution.component, coordinate_norm_one] using! norm_inner_le_norm (𝕜 := ℝ) (EuclideanSpace.single j (1 : ℝ)) (z.Du x))
  rw [one_mul] at hs
  have hsub : halfBox n r ⊆ halfBox n R := box_subset (halfLower_antitone hrR) (fun _ => hrR)
  exact (restrict_size_le hsub hm).trans (hs.trans z.gradient_size_le)

def Solution.sourceComponent (z : Solution A) (j : Fin (n + 1)) (x : Space (n + 1)) : ℝ :=
  inner ℝ (EuclideanSpace.single j 1) (z.G x)

def Solution.sourcePartial (z : Solution A) (j k : Fin (n + 1)) (x : Space (n + 1)) : ℝ :=
  inner ℝ (z.DG j x) (EuclideanSpace.single k 1)

theorem Solution.sourceComponent_weak (z : Solution A) (hrR : r ≤ R) (j k : Fin (n + 1)) :
    HasWeakPartial (halfBox n r) (EuclideanSpace.single k 1) (z.sourceComponent j) (z.sourcePartial j k) :=
  ((z.vector_weak j).restrict (box_subset (halfLower_antitone hrR) (fun _ => hrR))).weakPartial _

theorem Solution.sourcePartial_size_le (z : Solution A) (hrR : r ≤ R) (j k : Fin (n + 1)) :
    size (volume.restrict (halfBox n r)) (z.sourcePartial j k) ≤ z.sourceSize := by
  have hm : MemLp (z.sourcePartial j k) 2 (volume.restrict (halfBox n R)) :=
    (z.vector_weak j).2.1.inner_const (EuclideanSpace.single k 1)
  have hs := size_le_mul (z.vector_weak j).2.1 hm zero_le_one (Eventually.of_forall fun x =>
    show ‖z.sourcePartial j k x‖ ≤ 1 * ‖z.DG j x‖ from by
      simpa only [Solution.sourcePartial, coordinate_norm_one, one_mul, mul_one] using!
        norm_inner_le_norm (𝕜 := ℝ) (z.DG j x) (EuclideanSpace.single k (1 : ℝ)))
  rw [one_mul] at hs
  have hsub : halfBox n r ⊆ halfBox n R := box_subset (halfLower_antitone hrR) (fun _ => hrR)
  exact (restrict_size_le hsub hm).trans (hs.trans (z.sourceGradient_size_le j))

end HotSpots.BoundaryPDE
