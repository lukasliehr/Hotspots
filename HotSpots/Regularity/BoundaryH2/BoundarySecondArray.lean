import HotSpots.Regularity.BoundaryH2.BoundaryHessian
import HotSpots.Regularity.BoundaryH2.SecondWeakArray

/-! The actual boundary solution has an order-two weak array on every
smaller half box, with a uniform bound in its sum-of-squares Sobolev norm. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.BoundaryPDE
open Rectangles L2Raw
variable {n : ℕ} {r R : ℝ}

theorem Coefficients.second_array (A : Coefficients n R) (hr : 0 < r) (hrR : r < R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : Solution A, ∃ U : WeakArray.graph (halfBox n r) 2,
      WeakArray.scalarMap (halfBox n r) 2 U =ᵐ[volume.restrict (halfBox n r)] z.u ∧
      ‖U‖ ≤ C * (size (volume.restrict (halfBox n R)) z.u + z.sourceSize) := by
  obtain ⟨C, hC, hh⟩ := A.exists_hessian hr hrR
  let N : ℝ := (Fintype.card (WeakArray.Word (n + 1) 2) + 1 : ℕ)
  have hN : 0 ≤ N := Nat.cast_nonneg _
  refine ⟨N * (1 + C), mul_nonneg hN (by linarith), ?_⟩
  intro z
  obtain ⟨H⟩ := hh z
  have hsub : halfBox n r ⊆ halfBox n R := box_subset (halfLower_antitone hrR.le) (fun _ => hrR.le)
  have hu := z.weak.restrict hsub
  let f := hu.1.toLp z.u
  let g := fun j => (z.first_partial hrR.le j).2.1.toLp (z.component j)
  have hg (j : Fin (n + 1)) : HasWeakPartial (halfBox n r) (EuclideanSpace.single j 1) f (g j) :=
    (z.first_partial hrR.le j).congr hu.1.coeFn_toLp.symm (z.first_partial hrR.le j).2.1.coeFn_toLp.symm
  have hH (i j : Fin (n + 1)) : HasWeakPartial (halfBox n r) (EuclideanSpace.single i 1) (g j) (H.entry i j) :=
    (H.weak i j).congr (z.first_partial hrR.le j).2.1.coeFn_toLp.symm EventuallyEq.rfl
  let U : WeakArray.graph (halfBox n r) 2 :=
    ⟨WeakArray.secondAmbient f g H.entry, WeakArray.secondAmbient_mem f g H.entry hg hH⟩
  refine ⟨U, ?_, ?_⟩
  · change WeakArray.secondAmbient f g H.entry (WeakArray.root (n + 1) 2) =ᵐ[_] z.u
    rw [WeakArray.secondAmbient_root]
    exact hu.1.coeFn_toLp
  · let M := size (volume.restrict (halfBox n R)) z.u + z.sourceSize
    have hM : 0 ≤ M := add_nonneg (size_nonneg _) z.sourceSize_nonneg
    have hCM := mul_nonneg hC hM
    have h₀ := size_nonneg (μ := volume.restrict (halfBox n R)) z.u
    have hf : ‖f‖ ≤ (1 + C) * M := by
      have ht := restrict_size_le hsub z.weak.1
      rw [size_eq_norm hu.1] at ht
      change ‖f‖ ≤ _ at ht
      dsimp only [M] at hCM ⊢
      nlinarith only [ht, hCM, z.sourceSize_nonneg]
    have hgb (j : Fin (n + 1)) : ‖g j‖ ≤ (1 + C) * M := by
      have ht := z.component_size_le hrR.le j
      rw [size_eq_norm (z.first_partial hrR.le j).2.1] at ht
      change ‖g j‖ ≤ _ at ht
      dsimp only [M] at hCM ⊢
      nlinarith only [ht, hCM, h₀]
    have hHb (i j : Fin (n + 1)) : ‖H.entry i j‖ ≤ (1 + C) * M := by
      have ht := H.norm_bound i j
      have hc₀ := mul_nonneg hC h₀
      dsimp only [M] at hM ⊢
      nlinarith only [ht, hc₀, hM]
    have ht := WeakArray.norm_le_card_bound U (mul_nonneg (by linarith : 0 ≤ 1 + C) hM)
      (WeakArray.secondAmbient_bound f g H.entry hf hgb hHb)
    change ‖U‖ ≤ N * ((1 + C) * M) at ht
    simpa only [mul_assoc, M] using ht

end HotSpots.BoundaryPDE
