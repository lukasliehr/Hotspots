import HotSpots.Sobolev.Cylinder.CylinderAxialDerivative

/-! The transverse component of the original Euclidean gradient and its
identification with the gradient of each transverse section. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set

namespace HotSpots.Cylinder

def transverse (n : ℕ) : Space (n + 1) →L[ℝ] Space n :=
  (ContinuousLinearMap.snd ℝ ℝ (Space n)).comp (coordinate n).toContinuousLinearMap

def transverseLift (n : ℕ) : Space n →L[ℝ] Space (n + 1) :=
  (point n).toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ ℝ (Space n))

theorem transverse_norm_le (n : ℕ) (z : Space (n + 1)) : ‖transverse n z‖ ≤ ‖z‖ := by
  have h := norm_sq_split n z
  change ‖(coordinate n z).2‖ ≤ ‖z‖
  nlinarith [norm_nonneg ((coordinate n z).2), norm_nonneg z, sq_nonneg ‖(coordinate n z).1‖]

theorem inner_transverseLift (n : ℕ) (z : Space (n + 1)) (v : Space n) :
    inner ℝ z (transverseLift n v) = inner ℝ (transverse n z) v := by
  change inner ℝ z (point n (0, v)) = inner ℝ (coordinate n z).2 v
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_succ]

theorem inner_split (n : ℕ) (z v : Space (n + 1)) :
    inner ℝ z v = axial n z * axial n v + inner ℝ (transverse n z) (transverse n v) := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_succ,
    axial, transverse, mul_comm]

theorem point_transverse_hasFDerivAt (n : ℕ) (x : ℝ) (y : Space n) :
    HasFDerivAt (fun z => point n (x, z)) (transverseLift n) y := by
  exact (point n).hasFDerivAt.comp y (hasFDerivAt_prodMk_right (𝕜 := ℝ) x y)

theorem transverse_section_gradient {n : ℕ} {F : Space (n + 1) → ℝ} (x : ℝ) (y : Space n)
    (hF : DifferentiableAt ℝ F (point n (x, y))) :
    gradient (fun z => F (point n (x, z))) y = transverse n (gradient F (point n (x, y))) := by
  have hd := hF.hasFDerivAt.comp y (point_transverse_hasFDerivAt n x y)
  simp only [Function.comp_def] at hd
  apply ext_inner_right ℝ
  intro v
  rw [inner_gradient_left, hd.fderiv]
  change (fderiv ℝ F (point n (x, y))) (transverseLift n v) = _
  rw [← inner_gradient_left, inner_transverseLift]

end HotSpots.Cylinder
