import HotSpots.Heat.Gradient.CoordinateBochner
import HotSpots.Heat.Gradient.SpaceTimeDiffusion
import HotSpots.Heat.Gradient.ResidualLinear

/-! Exact cancellation in the Bernstein auxiliary function. -/

noncomputable section
set_option autoImplicit false
open Set Filter
open scoped Topology ContDiff

namespace HotSpots.ClassicalPDE
variable {d : ℕ}

def timeWeight (s : ℝ) (p : ℝ × Space d) : ℝ := p.1 - s

theorem timeWeight_contDiff (s : ℝ) : ContDiff ℝ ∞ (timeWeight (d := d) s) :=
  contDiff_fst.sub contDiff_const

theorem timeWeight_directional (s : ℝ) (v p : ℝ × Space d) : directional v (timeWeight s) p = v.1 := by
  have hh : HasFDerivAt (timeWeight s) (ContinuousLinearMap.fst ℝ ℝ (Space d)) p :=
    hasFDerivAt_fst.sub_const s
  rw [directional, hh.fderiv]
  rfl

theorem timeWeight_residual (s : ℝ) (b : Fin d → ℝ × Space d → ℝ) (p : ℝ × Space d) :
    residual spaceBasis b timeDirection (timeWeight s) p = 1 := by
  have he (v : ℝ × Space d) : directional v (timeWeight s) = fun _ => v.1 :=
    funext (timeWeight_directional s v)
  unfold residual diffusion
  simp_rw [he]
  simp [directional, spaceBasis, spatialDirection, timeDirection]

theorem timeWeight_mul_residual {F : ℝ × Space d → ℝ} {p : ℝ × Space d}
    (hF : ContDiffAt ℝ 2 F p) (s : ℝ) (b : Fin d → ℝ × Space d → ℝ) :
    residual spaceBasis b timeDirection (fun y => timeWeight s y * F y) p =
      F p + timeWeight s p * residual spaceBasis b timeDirection F p := by
  rw [residual_mul spaceBasis b timeDirection ((timeWeight_contDiff s).contDiffAt.of_le (by decide)) hF,
    timeWeight_residual]
  simp only [timeWeight_directional, spaceBasis, spatialDirection, mul_one, zero_mul, Finset.sum_const_zero,
    mul_zero, sub_zero, add_comm]

theorem coordinateEnergy_contDiffAt {F : ℝ × Space d → ℝ} {p : ℝ × Space d} {m n : ℕ∞ω}
    (hF : ContDiffAt ℝ n F p) (hmn : m + 1 ≤ n) :
    ContDiffAt ℝ m (coordinateEnergy spaceBasis F) p := by
  exact ContDiffAt.sum (fun i _ => (directional_contDiffAt hF hmn (spaceBasis i)).pow 2)

def bernsteinAux (F : ℝ × Space d → ℝ) (s : ℝ) (p : ℝ × Space d) : ℝ :=
  timeWeight s p * coordinateEnergy spaceBasis F p + (1 / 2 : ℝ) * F p ^ 2

theorem bernsteinAux_contDiffAt {F : ℝ × Space d → ℝ} {p : ℝ × Space d}
    (hF : ContDiffAt ℝ 4 F p) (s : ℝ) : ContDiffAt ℝ 2 (bernsteinAux F s) p :=
  (((timeWeight_contDiff s).contDiffAt.of_le (by decide)).mul
    (coordinateEnergy_contDiffAt hF (by norm_num))).add
    (contDiffAt_const.mul ((hF.of_le (show (2 : ℕ∞ω) ≤ 4 by norm_num)).pow 2))

theorem bernsteinAux_residual {F : ℝ × Space d → ℝ} {p : ℝ × Space d}
    (hF : ContDiffAt ℝ 4 F p) (s : ℝ) (b : Fin d → ℝ × Space d → ℝ)
    (hb : ∀ i, DifferentiableAt ℝ (b i) p)
    (heq : directional timeDirection F =ᶠ[𝓝 p] diffusion spaceBasis b F) :
    residual spaceBasis b timeDirection (bernsteinAux F s) p =
      -2 * timeWeight s p *
      ((∑ i, ∑ k, directional (spaceBasis k) (directional (spaceBasis i) F) p ^ 2) +
      ∑ i, ∑ k, directional (spaceBasis i) (b k) p * directional (spaceBasis i) F p * directional (spaceBasis k) F p) := by
  have hE : ContDiffAt ℝ 2 (coordinateEnergy spaceBasis F) p := coordinateEnergy_contDiffAt hF (by norm_num)
  have hT : ContDiffAt ℝ 2 (timeWeight s) p := (timeWeight_contDiff s).contDiffAt.of_le (by decide)
  have hQ : ContDiffAt ℝ 2 (fun y => F y ^ 2) p := (hF.of_le (show (2 : ℕ∞ω) ≤ 4 by norm_num)).pow 2
  change residual spaceBasis b timeDirection (fun y => timeWeight s y * coordinateEnergy spaceBasis F y +
    (1 / 2 : ℝ) • (F y ^ 2)) p = _
  rw [residual_add spaceBasis b timeDirection (hT.mul hE) (hQ.const_smul (1 / 2 : ℝ)),
    timeWeight_mul_residual hE, residual_const_smul spaceBasis b timeDirection hQ,
    coordinate_bochner spaceBasis b timeDirection (hF.of_le (by norm_num)) hb heq,
    heat_square_residual spaceBasis b timeDirection (hF.of_le (by norm_num)) heq.eq_of_nhds]
  ring

theorem bernsteinAux_residual_nonpos {U : Space d → ℝ} {O : Set (Space d)}
    {F : ℝ × Space d → ℝ} {t s : ℝ} {x : Space d}
    (hF : ContDiffAt ℝ 4 F (t, x)) (hU : ContDiffAt ℝ 2 U x)
    (hc : ConvexOn ℝ O U) (hO : O ∈ 𝓝 x) (hst : s ≤ t)
    (heq : directional timeDirection F =ᶠ[𝓝 (t, x)] diffusion spaceBasis (potentialDrift U) F) :
    residual spaceBasis (potentialDrift U) timeDirection (bernsteinAux F s) (t, x) ≤ 0 := by
  rw [bernsteinAux_residual hF s (potentialDrift U)
    (fun i => (potentialDrift_contDiffAt hU (m := 1) (by norm_num) t i).differentiableAt (by norm_num)) heq]
  rw [spatial_hessian_contraction hU (hF.differentiableAt (by norm_num))]
  have hs : 0 ≤ ∑ i, ∑ k, directional (spaceBasis k) (directional (spaceBasis i) F) (t, x) ^ 2 :=
    Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun k _ => sq_nonneg _))
  have hh := convex_hessian_nonneg hc hO hU (gradient (spatialSlice F t) x)
  exact mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sub_nonneg.mpr hst)) (add_nonneg hs hh)

end HotSpots.ClassicalPDE
