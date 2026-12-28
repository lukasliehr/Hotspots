import HotSpots.Heat.Gradient.BernsteinAuxiliary
import HotSpots.Heat.Gradient.NeumannBoundaryCurvature

/-! The Bernstein auxiliary function has the required outward sign on the
actual regular convex level. -/

noncomputable section
set_option autoImplicit false
open Set Filter
open scoped Topology ContDiff

namespace HotSpots.ClassicalPDE
variable {d : ℕ}

theorem bernsteinAux_value {F : ℝ × Space d → ℝ} {t : ℝ} {x : Space d}
    (hF : DifferentiableAt ℝ F (t, x)) (s : ℝ) :
    bernsteinAux F s (t, x) = (t - s) * ‖gradient (spatialSlice F t) x‖ ^ 2 + (1 / 2 : ℝ) * F (t, x) ^ 2 := by
  rw [bernsteinAux, coordinateEnergy, ← spatialSlice_gradient_square hF]
  rfl

theorem bernsteinAux_start (F : ℝ × Space d → ℝ) (s : ℝ) (x : Space d) :
    bernsteinAux F s (s, x) = (1 / 2 : ℝ) * F (s, x) ^ 2 := by
  simp [bernsteinAux, timeWeight]

theorem bernsteinAux_normal_nonpos {q : Space d → ℝ} {c : ℝ}
    {F : ℝ × Space d → ℝ} {t s : ℝ} {x : Space d}
    (hq : ContDiff ℝ ∞ q) (hc : ConvexOn ℝ univ q) (hx : q x = c)
    (hg : gradient q x ≠ 0) (hF : ContDiffAt ℝ 4 F (t, x)) (hst : s ≤ t)
    (hn : ∀ y, q y = c → inner ℝ (gradient (spatialSlice F t) y) (NormalCoordinates.unitNormal (gradient q y)) = 0) :
    inner ℝ (gradient (spatialSlice (bernsteinAux F s) t) x) (NormalCoordinates.unitNormal (gradient q x)) ≤ 0 := by
  let n := NormalCoordinates.unitNormal (gradient q x)
  let f := spatialSlice F t
  have hf : ContDiffAt ℝ 2 f x := spatialSlice_contDiffAt (hF.of_le (by norm_num))
  have hg2 : DifferentiableAt ℝ (fun y => ‖gradient f y‖ ^ 2) x := (gradient_differentiableAt hf).norm_sq ℝ
  have hfd := hf.differentiableAt (by norm_num)
  have he : spatialSlice (bernsteinAux F s) t =ᶠ[𝓝 x]
      fun y => (t - s) • (‖gradient f y‖ ^ 2) + (1 / 2 : ℝ) • (f y ^ 2) := by
    have hp : Tendsto (fun y : Space d => (t, y)) (𝓝 x) (𝓝 (t, x)) :=
      continuousAt_const.prodMk continuousAt_id
    filter_upwards [hp.eventually (hF.eventually (by norm_num))] with y hy
    exact bernsteinAux_value (hy.differentiableAt (by norm_num)) s
  rw [inner_gradient_left]
  change directional n (spatialSlice (bernsteinAux F s) t) x ≤ 0
  rw [directional_congr he n]
  have hA : DifferentiableAt ℝ (fun y => (t - s) • (‖gradient f y‖ ^ 2)) x := hg2.const_smul (t - s)
  have hSq : DifferentiableAt ℝ (fun y => f y ^ 2) x := hfd.pow 2
  have hB : DifferentiableAt ℝ (fun y => (1 / 2 : ℝ) • (f y ^ 2)) x := hSq.const_smul (1 / 2 : ℝ)
  rw [directional_add hA hB, directional_const_smul hg2, directional_const_smul hSq, directional_square hfd]
  have hn0 : directional n f x = 0 := by
    rw [directional, ← inner_gradient_left]
    exact hn x hx
  have hn2 : directional n (fun y => ‖gradient f y‖ ^ 2) x ≤ 0 := by
    rw [directional, ← inner_gradient_left]
    exact neumann_gradient_normal_nonpos hq hc hx hg hf hn
  simp only [smul_eq_mul, hn0, mul_zero, add_zero]
  exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hst) hn2

end HotSpots.ClassicalPDE
