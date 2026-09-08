import HotSpots.Foundations.BoundarySecondArray
import HotSpots.Foundations.L2RawSobolevNorm

/-! Full-test boundary H2 regularity with the original scalar H1 norm,
the L2 source norm, and the vector H1 norm (the Euclidean sum of the
coordinate H1 graph norms). The dimension n+1 includes dimension one. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.BoundaryPDE
open Rectangles L2Raw
variable {n : ℕ} {r R : ℝ} {A : Coefficients n R}

def Solution.vectorGraph (z : Solution A) :
    PiLp 2 (fun _ : Fin (n + 1) => Sobolev.graph (halfBox n R)) :=
  WithLp.toLp 2 (fun i => Sobolev.ofHasH1Gradient (z.vector_weak i))

def Solution.dataNorm (z : Solution A) : ℝ :=
  ‖Sobolev.ofHasH1Gradient z.weak‖ + size (volume.restrict (halfBox n R)) z.f + ‖z.vectorGraph‖

theorem Solution.dataNorm_nonneg (z : Solution A) : 0 ≤ z.dataNorm := by
  exact add_nonneg (add_nonneg (norm_nonneg _) (size_nonneg _)) (norm_nonneg _)

theorem Solution.sourceSize_le_dataNorm (z : Solution A) :
    size (volume.restrict (halfBox n R)) z.u + z.sourceSize ≤ (n + 2 : ℕ) * z.dataNorm := by
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    (gradient_size_le_h1 (z.vector_weak i)).trans (PiLp.norm_apply_le z.vectorGraph i))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  have hu := scalar_size_le_h1 z.weak
  have hg := gradient_size_le_h1 z.weak
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hnU := mul_nonneg hn (norm_nonneg (Sobolev.ofHasH1Gradient z.weak))
  have hnF := mul_nonneg hn (size_nonneg (μ := volume.restrict (halfBox n R)) z.f)
  have hF := size_nonneg (μ := volume.restrict (halfBox n R)) z.f
  have hV := norm_nonneg z.vectorGraph
  unfold sourceSize dataNorm
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at hs ⊢
  nlinarith only [hs, hu, hg, hnU, hnF, hF, hV]

theorem Coefficients.boundary_h2 (A : Coefficients n R) (hr : 0 < r) (hrR : r < R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : Solution A, ∃ U : WeakArray.graph (halfBox n r) 2,
      WeakArray.scalarMap (halfBox n r) 2 U =ᵐ[volume.restrict (halfBox n r)] z.u ∧
      ‖U‖ ≤ C * (‖Sobolev.ofHasH1Gradient z.weak‖ +
        size (volume.restrict (halfBox n R)) z.f + ‖z.vectorGraph‖) := by
  obtain ⟨C, hC, h⟩ := A.second_array hr hrR
  refine ⟨C * (n + 2 : ℕ), mul_nonneg hC (Nat.cast_nonneg _), ?_⟩
  intro z
  obtain ⟨U, hu, hb⟩ := h z
  refine ⟨U, hu, ?_⟩
  have ht := hb.trans (mul_le_mul_of_nonneg_left z.sourceSize_le_dataNorm hC)
  simpa only [Solution.dataNorm, mul_assoc] using ht

end HotSpots.BoundaryPDE
