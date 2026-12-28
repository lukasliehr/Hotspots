import HotSpots.Regularity.BoundaryH2.BoundaryEnergyInequality

/-! Data for the full-test boundary equation. These records contain only
the original C1 ellipticity and H1/L2 hypotheses, with no regularity conclusion. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.BoundaryPDE
open Rectangles L2Raw

structure Coefficients (n : ℕ) (R : ℝ) where
  matrix : Space (n + 1) → Space (n + 1) →L[ℝ] Space (n + 1)
  regular : ContDiffOn ℝ 1 matrix (halfBox n R)
  bound : ℝ
  derivBound : ℝ
  bound_nonneg : 0 ≤ bound
  derivBound_nonneg : 0 ≤ derivBound
  bounded : ∀ x ∈ halfBox n R, ‖matrix x‖ ≤ bound
  deriv_bounded : ∀ x ∈ halfBox n R, ‖fderiv ℝ matrix x‖ ≤ derivBound
  ellipticity : ℝ
  ellipticity_pos : 0 < ellipticity
  elliptic : ∀ x ∈ halfBox n R, ∀ z : Space (n + 1),
    ellipticity * ‖z‖ ^ 2 ≤ inner ℝ (matrix x z) z

structure Solution {n : ℕ} {R : ℝ} (A : Coefficients n R) where
  u : Space (n + 1) → ℝ
  Du : Space (n + 1) → Space (n + 1)
  f : Space (n + 1) → ℝ
  G : Space (n + 1) → Space (n + 1)
  DG : Fin (n + 1) → Space (n + 1) → Space (n + 1)
  weak : HasH1Gradient (halfBox n R) u Du
  source : MemLp f 2 (volume.restrict (halfBox n R))
  vector : MemLp G 2 (volume.restrict (halfBox n R))
  vector_weak : ∀ i, HasH1Gradient (halfBox n R)
    (fun x => inner ℝ (EuclideanSpace.single i 1) (G x)) (DG i)
  equation : WeakEquation R A.matrix Du f G

variable {n : ℕ} {R : ℝ}

def Solution.sourceSize {A : Coefficients n R} (z : Solution A) : ℝ :=
  size (volume.restrict (halfBox n R)) z.Du + size (volume.restrict (halfBox n R)) z.f +
    ∑ i, size (volume.restrict (halfBox n R)) (z.DG i)

theorem Solution.sourceSize_nonneg {A : Coefficients n R} (z : Solution A) : 0 ≤ z.sourceSize := by
  exact add_nonneg (add_nonneg (size_nonneg _) (size_nonneg _))
    (Finset.sum_nonneg fun _ _ => size_nonneg _)

def Coefficients.cutoffConstant (A : Coefficients n R) (B : ℝ) : ℝ :=
  1 + ((1 + 2 * A.bound * B + A.derivBound) + (2 * B + 2 * A.derivBound * B)) / A.ellipticity

theorem Coefficients.cutoffConstant_nonneg (A : Coefficients n R) {B : ℝ} (hB : 0 ≤ B) :
    0 ≤ A.cutoffConstant B := by
  have h₀ := A.bound_nonneg
  have h₁ := A.derivBound_nonneg
  have hκ := A.ellipticity_pos
  unfold Coefficients.cutoffConstant
  positivity

theorem Solution.cutoff_bound {A : Coefficients n R} (z : Solution A)
    {s h B : ℝ} (hs : 0 < s) (hsmall : s + |h| < R) (hh : h ≠ 0)
    (η : SmoothCutoff.Coefficient (n + 1)) (hη : tsupport η ⊆ fullBox (n + 1) s)
    (hηb : ∀ x, |η x| ≤ 1) (hB : 0 ≤ B) (hBη : ∀ x, ‖gradient η x‖ ≤ B)
    (a : Fin (n + 1)) (ha : a ≠ Fin.last n) :
    size (volume.restrict (halfBox n s)) (BoundaryEnergy.principal η (EuclideanSpace.single a 1) h z.Du) ≤
      A.cutoffConstant B * z.sourceSize := by
  exact EllipticDifference.data_energy_absorb A.ellipticity_pos A.bound_nonneg A.derivBound_nonneg hB
    (size_nonneg _) (size_nonneg _) (Finset.sum_nonneg fun _ _ => size_nonneg _) (size_nonneg _)
    (BoundaryEnergy.energy_inequality hs hsmall hh η hη hηb hB hBη a ha A.regular
      A.bound_nonneg A.derivBound_nonneg A.bounded A.deriv_bounded A.elliptic z.weak z.source
      z.vector z.vector_weak z.equation)

end HotSpots.BoundaryPDE
