import HotSpots.Assembly.ExtremaLimits
import HotSpots.Sobolev.Cylinder.CylinderTraceBoundary

/-! The attained fiber supremum and its transverse Lipschitz estimate. -/
noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory
open scoped NNReal
namespace HotSpots.Cylinder
variable {n : ℕ} {A : ℝ} {B : Set (Space n)}

def fiberSup (A : ℝ) (f : Space (n + 1) → ℝ) (y : Space n) : ℝ :=
  sSup ((fun x => |f (point n (x, y))|) '' Icc 0 A)

theorem fiber_continuous (hA : 0 < A) {f : Space (n + 1) → ℝ}
    (hf : ContinuousOn f (closure (domain A B))) {y : Space n} (hy : y ∈ closure B) :
    ContinuousOn (fun x => f (point n (x, y))) (Icc 0 A) :=
  hf.comp ((point n).continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
    (fun _ hx => point_mem_closure hA hx hy)

theorem fiberSup_attained (hA : 0 < A) {f : Space (n + 1) → ℝ}
    (hf : ContinuousOn f (closure (domain A B))) {y : Space n} (hy : y ∈ closure B) :
    ∃ x ∈ Icc 0 A, |f (point n (x, y))| = fiberSup A f y :=
  (isCompact_Icc.image_of_continuousOn (fiber_continuous hA hf hy).abs).sSup_mem
    ((show (Icc 0 A).Nonempty from ⟨0, le_rfl, hA.le⟩).image _)

theorem le_fiberSup (hA : 0 < A) {f : Space (n + 1) → ℝ}
    (hf : ContinuousOn f (closure (domain A B))) {y : Space n} (hy : y ∈ closure B)
    {x : ℝ} (hx : x ∈ Icc 0 A) : |f (point n (x, y))| ≤ fiberSup A f y :=
  ((isCompact_Icc.image_of_continuousOn (fiber_continuous hA hf hy).abs).isLUB_sSup
    ((show (Icc 0 A).Nonempty from ⟨0, le_rfl, hA.le⟩).image _)).1 (mem_image_of_mem _ hx)

theorem fiberSup_nonneg (hA : 0 < A) {f : Space (n + 1) → ℝ}
    (hf : ContinuousOn f (closure (domain A B))) {y : Space n} (hy : y ∈ closure B) :
    0 ≤ fiberSup A f y :=
  (abs_nonneg _).trans (le_fiberSup hA hf hy (show (0 : ℝ) ∈ Icc 0 A from ⟨le_rfl, hA.le⟩))

theorem fiberSup_lipschitz (hA : 0 < A) {f : Space (n + 1) → ℝ} {L : ℝ≥0}
    (hf : ContinuousOn f (closure (domain A B)))
    (hL : ∀ x ∈ Icc 0 A, ∀ y ∈ closure B, ∀ z ∈ closure B,
      |f (point n (x, y)) - f (point n (x, z))| ≤ L * dist y z) :
    LipschitzOnWith L (fiberSup A f) (closure B) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro y hy z hz
  rw [Real.dist_eq]
  apply compact_maximum_stability isCompact_Icc ⟨0, le_rfl, hA.le⟩
    (fiber_continuous hA hf hy).abs (fiber_continuous hA hf hz).abs
  intro x hx
  exact (abs_abs_sub_abs_le_abs_sub _ _).trans (hL x hx y hy z hz)

end HotSpots.Cylinder
