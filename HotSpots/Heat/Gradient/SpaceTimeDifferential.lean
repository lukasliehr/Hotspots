import HotSpots.Heat.Gradient.DirectionalCalculus
import HotSpots.Heat.Gradient.SpatialExtremum

/-! Space-time coordinate derivatives agree with the original spatial
gradient, Euclidean Laplacian, and ordinary time derivative. -/

noncomputable section
set_option autoImplicit false
open Set Filter Laplacian
open scoped Topology ContDiff

namespace HotSpots.ClassicalPDE
variable {d : ℕ}

def timeDirection : ℝ × Space d := (1, 0)
def spatialDirection (v : Space d) : ℝ × Space d := (0, v)
def spaceBasis (i : Fin d) : ℝ × Space d := spatialDirection (EuclideanSpace.basisFun (Fin d) ℝ i)
def spatialSlice (F : ℝ × Space d → ℝ) (t : ℝ) (x : Space d) : ℝ := F (t, x)
def spaceLift (f : Space d → ℝ) (p : ℝ × Space d) : ℝ := f p.2

theorem spatialSlice_contDiffAt {F : ℝ × Space d → ℝ} {t : ℝ} {x : Space d} {n : ℕ∞ω}
    (hF : ContDiffAt ℝ n F (t, x)) : ContDiffAt ℝ n (spatialSlice F t) x :=
  hF.comp x (contDiffAt_const.prodMk contDiffAt_id)

theorem spatialSlice_directional {F : ℝ × Space d → ℝ} {t : ℝ} {x : Space d}
    (hF : DifferentiableAt ℝ F (t, x)) (v : Space d) :
    directional v (spatialSlice F t) x = directional (spatialDirection v) F (t, x) := by
  have hp : HasFDerivAt (fun y : Space d => (t, y)) (ContinuousLinearMap.inr ℝ ℝ (Space d)) x :=
    (hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)
  have hh := hF.hasFDerivAt.comp x hp
  change HasFDerivAt (spatialSlice F t) ((fderiv ℝ F (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ (Space d))) x at hh
  rw [directional, hh.fderiv]
  rfl

theorem spatialSlice_second {F : ℝ × Space d → ℝ} {t : ℝ} {x : Space d}
    (hF : ContDiffAt ℝ 2 F (t, x)) (u v : Space d) :
    directional u (directional v (spatialSlice F t)) x =
      directional (spatialDirection u) (directional (spatialDirection v) F) (t, x) := by
  have hp : Tendsto (fun y : Space d => (t, y)) (𝓝 x) (𝓝 (t, x)) :=
    continuousAt_const.prodMk continuousAt_id
  have he : directional v (spatialSlice F t) =ᶠ[𝓝 x]
      spatialSlice (directional (spatialDirection v) F) t := by
    filter_upwards [hp.eventually (hF.eventually (by norm_num))] with y hy
    exact spatialSlice_directional (hy.differentiableAt (by norm_num)) v
  rw [directional_congr he u]
  exact spatialSlice_directional
    ((directional_contDiffAt hF (m := 1) (by norm_num) (spatialDirection v)).differentiableAt (by norm_num)) u

theorem spatialSlice_laplacian {F : ℝ × Space d → ℝ} {t : ℝ} {x : Space d}
    (hF : ContDiffAt ℝ 2 F (t, x)) :
    (Δ (spatialSlice F t)) x = ∑ i, directional (spaceBasis i) (directional (spaceBasis i) F) (t, x) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun (Fin d) ℝ)]
  apply Finset.sum_congr rfl
  intro i _
  rw [iteratedFDeriv_two_apply]
  rw [← directional_second (spatialSlice_contDiffAt hF), spatialSlice_second hF]
  rfl

theorem spatialSlice_gradient_component {F : ℝ × Space d → ℝ} {t : ℝ} {x : Space d}
    (hF : DifferentiableAt ℝ F (t, x)) (i : Fin d) :
    inner ℝ (gradient (spatialSlice F t) x) (EuclideanSpace.basisFun (Fin d) ℝ i) =
      directional (spaceBasis i) F (t, x) := by
  rw [inner_gradient_left]
  exact spatialSlice_directional hF _

theorem spatialSlice_gradient_square {F : ℝ × Space d → ℝ} {t : ℝ} {x : Space d}
    (hF : DifferentiableAt ℝ F (t, x)) :
    ‖gradient (spatialSlice F t) x‖ ^ 2 = ∑ i, directional (spaceBasis i) F (t, x) ^ 2 := by
  rw [← (EuclideanSpace.basisFun (Fin d) ℝ).sum_sq_norm_inner_right]
  apply Finset.sum_congr rfl
  intro i _
  rw [real_inner_comm, spatialSlice_gradient_component hF]
  simp only [Real.norm_eq_abs, sq_abs]

theorem spaceLift_contDiffAt {f : Space d → ℝ} {t : ℝ} {x : Space d} {n : ℕ∞ω}
    (hf : ContDiffAt ℝ n f x) : ContDiffAt ℝ n (spaceLift f) (t, x) :=
  hf.comp (t, x) contDiffAt_snd

theorem spaceLift_directional {f : Space d → ℝ} {t : ℝ} {x : Space d}
    (hf : DifferentiableAt ℝ f x) (v : Space d) :
    directional (spatialDirection v) (spaceLift f) (t, x) = directional v f x := by
  have hp : HasFDerivAt (fun p : ℝ × Space d => p.2) (ContinuousLinearMap.snd ℝ ℝ (Space d)) (t, x) :=
    hasFDerivAt_snd
  have hh := hf.hasFDerivAt.comp (t, x) hp
  change HasFDerivAt (spaceLift f) ((fderiv ℝ f x).comp (ContinuousLinearMap.snd ℝ ℝ (Space d))) (t, x) at hh
  rw [directional, hh.fderiv]
  rfl

theorem time_hasDerivAt {F : ℝ × Space d → ℝ} {t : ℝ} {x : Space d}
    (hF : DifferentiableAt ℝ F (t, x)) :
    HasDerivAt (fun s => F (s, x)) (directional timeDirection F (t, x)) t := by
  have hp : HasDerivAt (fun s : ℝ => (s, x)) (1, 0) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
  exact hF.hasFDerivAt.comp_hasDerivAt t hp

end HotSpots.ClassicalPDE
