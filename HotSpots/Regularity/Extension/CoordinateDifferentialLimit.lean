import HotSpots.Regularity.Extension.SmoothWeakArray
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Topology.MetricSpace.Pseudo.Pi

/-! Assemble coordinate limits into the actual Fréchet derivative and pass
uniform limits in the elementary theorem on convergence of derivatives. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology ContDiff

namespace HotSpots.CoordinateDifferential
variable {d : ℕ}

def assembleL (d : ℕ) : (Fin d → ℝ) →L[ℝ] (Space d →L[ℝ] ℝ) :=
  ∑ i : Fin d, (ContinuousLinearMap.proj i).smulRight (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d => ℝ) i)

theorem assembleL_apply (c : Fin d → ℝ) (v : Space d) : assembleL d c v = ∑ i, c i * v i := by
  simp [assembleL]

theorem assembleL_single (c : Fin d → ℝ) (i : Fin d) : assembleL d c (EuclideanSpace.single i 1) = c i := by
  rw [assembleL_apply]
  simp

theorem assembleL_coordinates (L : Space d →L[ℝ] ℝ) :
    assembleL d (fun i => L (EuclideanSpace.single i 1)) = L := by
  ext x
  rw [assembleL_apply]
  have hx : (∑ i : Fin d, x i • EuclideanSpace.single i 1) = x := by
    apply PiLp.ext
    intro j
    simp [Pi.single_apply]
  conv_rhs => rw [← hx]
  simp only [map_sum, map_smul, smul_eq_mul, mul_comm]

theorem uniformly_pi {α : Type*} {f : Fin d → ℕ → α → ℝ} {F : Fin d → α → ℝ}
    (hf : ∀ i, TendstoUniformly (f i) (F i) atTop) :
    TendstoUniformly (fun j x i => f i j x) (fun x i => F i x) atTop := by
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  filter_upwards [Filter.eventually_all.mpr (fun i => Metric.tendstoUniformly_iff.mp (hf i) ε hε)] with j hj x
  exact (dist_pi_lt_iff hε).mpr (fun i => hj i x)

theorem hasFDerivAt_limit {f : ℕ → Space d → ℝ} {F : Space d → ℝ} {G : Fin d → Space d → ℝ}
    (hf : ∀ j, Differentiable ℝ (f j))
    (hF : ∀ x, Tendsto (fun j => f j x) atTop (𝓝 (F x)))
    (hG : ∀ i, TendstoUniformly (fun j x => fderiv ℝ (f j) x (EuclideanSpace.single i 1)) (G i) atTop)
    (x : Space d) : HasFDerivAt F (assembleL d (fun i => G i x)) x := by
  have hp := uniformly_pi hG
  have ht := (assembleL d).uniformContinuous.comp_tendstoUniformly hp
  have hder : TendstoUniformly (fun j x => fderiv ℝ (f j) x) (fun x => assembleL d (fun i => G i x)) atTop := by
    simpa only [Function.comp_def, assembleL_coordinates] using ht
  exact hasFDerivAt_of_tendstoUniformly hder (fun j x => (hf j x).hasFDerivAt) hF x

end HotSpots.CoordinateDifferential
