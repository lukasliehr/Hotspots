import HotSpots.Regularity.SmoothHeat.LocalPotentialExtension
import Mathlib.Analysis.Convex.Deriv

/-! A smooth function with monotone gradient is convex on a convex set. -/

noncomputable section
set_option autoImplicit false
open Set
open scoped ContDiff

namespace HotSpots

theorem convexOn_of_gradient_monotone {d : ℕ} {D : Set (Space d)}
    {V : Space d → ℝ} (hD : Convex ℝ D) (hV : ContDiff ℝ ∞ V)
    (hmono : ∀ x ∈ D, ∀ y ∈ D,
      0 ≤ inner ℝ (gradient V x - gradient V y) (x - y)) :
    ConvexOn ℝ D V := by
  refine ⟨hD, ?_⟩
  intro x hx y hy a b ha hb hab
  let g : ℝ → ℝ := fun s => V (x + s • (y - x))
  have hgderiv (s : ℝ) :
      deriv g s = inner ℝ (gradient V (x + s • (y - x))) (y - x) := by
    have hline : HasDerivAt (fun r : ℝ => x + r • (y - x)) (y - x) s := by
      simpa using ((hasDerivAt_id s).smul_const (y - x)).const_add x
    have hcomp := ((hV.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt s hline
    rw [inner_gradient_left]
    exact hcomp.deriv
  have hgcont : ContinuousOn g (Icc (0 : ℝ) 1) := by
    exact (hV.continuous.comp
      (continuous_const.add (continuous_id.smul continuous_const))).continuousOn
  have hgdiff : DifferentiableOn ℝ g (interior (Icc (0 : ℝ) 1)) := by
    intro s hs
    have hline : HasDerivAt (fun r : ℝ => x + r • (y - x)) (y - x) s := by
      simpa using ((hasDerivAt_id s).smul_const (y - x)).const_add x
    exact (((hV.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt s hline).differentiableAt.differentiableWithinAt
  have hpoint (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : x + s • (y - x) ∈ D := by
    exact hD.add_smul_sub_mem hx hy hs
  have hgmono : MonotoneOn (deriv g) (interior (Icc (0 : ℝ) 1)) := by
    intro r hr s hs hrs
    rw [hgderiv r, hgderiv s]
    by_cases heq : r = s
    · subst s
      exact le_rfl
    have hrs' : r < s := lt_of_le_of_ne hrs heq
    have hm := hmono (x + s • (y - x)) (hpoint s (interior_subset hs))
      (x + r • (y - x)) (hpoint r (interior_subset hr))
    have hdiff :
        (x + s • (y - x)) - (x + r • (y - x)) = (s - r) • (y - x) := by
      module
    rw [hdiff, real_inner_smul_right] at hm
    have hnon :
        0 ≤ inner ℝ
          (gradient V (x + s • (y - x)) - gradient V (x + r • (y - x)))
          (y - x) := by
      nlinarith
    rw [inner_sub_left] at hnon
    linarith
  have hgconv := hgmono.convexOn_of_deriv (convex_Icc (0 : ℝ) 1) hgcont hgdiff
  have hi := hgconv.2 (show (0 : ℝ) ∈ Icc 0 1 by norm_num)
    (show (1 : ℝ) ∈ Icc 0 1 by norm_num) ha hb hab
  have he : x + b • (y - x) = a • x + b • y := by
    calc
      x + b • (y - x) = (a + b) • x + b • (y - x) := by rw [hab, one_smul]
      _ = a • x + b • y := by module
  norm_num [g] at hi
  rw [he] at hi
  simpa only [smul_eq_mul] using hi

end HotSpots
