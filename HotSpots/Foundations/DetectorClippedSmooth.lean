import HotSpots.Foundations.Detector
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! Smooth clipped detector and uniform bounds at every fixed derivative order. -/
noncomputable section
set_option autoImplicit false
open Set
open scoped ContDiff
namespace HotSpots.Detector

def clipped (astar δ : ℝ) (hδ : 0 < δ) (α : ℝ) (x : ℝ) : ℝ :=
  testFunction astar δ hδ (Clipping.scalar α x)

theorem clipped_eq (astar : ℝ) {δ : ℝ} (hδ : 0 < δ) {α : ℝ} (hα : 0 ≤ α) :
    clipped astar δ hδ α = fun x =>
      omega (width astar δ) (width_conditions astar hδ).1 (α * (x - 1)) -
      omega (width astar δ) (width_conditions astar hδ).1 (1 - x) := by
  funext x
  exact antisymmetric_clip_identity (omega_tsupport_open _ _) (width_conditions astar hδ).2.1 hα x

theorem clipped_contDiff (astar : ℝ) {δ : ℝ} (hδ : 0 < δ) {α : ℝ} (hα : 0 ≤ α) :
    ContDiff ℝ ∞ (clipped astar δ hδ α) := by
  rw [clipped_eq astar hδ hα]
  have hw := omega_contDiff (width astar δ) (width_conditions astar hδ).1
  exact (hw.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))).sub
    (hw.comp (contDiff_const.sub contDiff_id))

theorem affine_difference_iteratedDeriv {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w)
    (α : ℝ) (j : ℕ) (x : ℝ) :
    iteratedDeriv j (fun x => w (α * (x - 1)) - w (1 - x)) x =
      α ^ j * iteratedDeriv j w (α * (x - 1)) -
        (-1 : ℝ) ^ j * iteratedDeriv j w (1 - x) := by
  have hwj : ContDiff ℝ j w := hw.of_le (by exact_mod_cast (le_top : (j : ℕ∞) ≤ ⊤))
  have h₁ : ContDiff ℝ j (fun x => w (α * (x - 1))) :=
    hwj.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))
  have h₂ : ContDiff ℝ j (fun x => w (1 - x)) :=
    hwj.comp (contDiff_const.sub contDiff_id)
  rw [iteratedDeriv_fun_sub h₁.contDiffAt h₂.contDiffAt]
  have he : (fun x => w (α * (x - 1))) = (fun x => (fun r => w (α * r)) (x - 1)) := rfl
  rw [he, iteratedDeriv_comp_sub_const (n := j) (f := fun r => w (α * r)) (s := 1),
    iteratedDeriv_comp_const_mul hwj α, iteratedDeriv_comp_const_sub (n := j) (f := w) (s := 1)]
  rfl

theorem compact_iteratedDeriv_bound {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w)
    (hs : HasCompactSupport w) (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x, |iteratedDeriv j w x| ≤ C := by
  obtain ⟨C, hC⟩ := (hs.iteratedFDeriv (𝕜 := ℝ) j).exists_bound_of_continuous
    (hw.continuous_iteratedFDeriv (by exact_mod_cast (le_top : (j : ℕ∞) ≤ ⊤)))
  refine ⟨|C| + 1, by positivity, fun x => ?_⟩
  have hh := hC x
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs] at hh
  exact hh.trans (by linarith [le_abs_self C])

theorem clipped_derivative_bounds (astar : ℝ) {δ : ℝ} (hδ : 0 < δ) (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ α ∈ Icc (0 : ℝ) 1, ∀ x,
      |iteratedDeriv j (clipped astar δ hδ α) x| ≤ C := by
  let w := omega (width astar δ) (width_conditions astar hδ).1
  have hw : ContDiff ℝ ∞ w := omega_contDiff _ _
  obtain ⟨C, hC, hb⟩ := compact_iteratedDeriv_bound hw (omega_compactSupport _ _) j
  refine ⟨2 * C, by positivity, fun α hα x => ?_⟩
  rw [clipped_eq astar hδ hα.1, affine_difference_iteratedDeriv hw]
  have hp : |α| ^ j ≤ 1 := pow_le_one₀ (abs_nonneg α) (by rw [abs_of_nonneg hα.1]; exact hα.2)
  calc
    _ ≤ |α ^ j * iteratedDeriv j w (α * (x - 1))| +
        |(-1 : ℝ) ^ j * iteratedDeriv j w (1 - x)| := abs_sub _ _
    _ = |α| ^ j * |iteratedDeriv j w (α * (x - 1))| +
        |iteratedDeriv j w (1 - x)| := by rw [abs_mul, abs_mul, abs_pow, abs_pow]; norm_num
    _ ≤ 1 * C + C := add_le_add (mul_le_mul hp (hb _) (abs_nonneg _) (by positivity)) (hb _)
    _ = 2 * C := by ring

end HotSpots.Detector
