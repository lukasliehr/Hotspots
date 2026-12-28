import HotSpots.Heat.Gradient.QuadraticParabolicBarrier

/-! Euclidean derivative identities used by the two-point heat maximum
argument.  Simultaneous translation makes the nonsmooth distance term
constant, so its second derivatives never enter the trace estimate. -/

noncomputable section
set_option autoImplicit false
open Set Filter Laplacian InnerProductSpace
open scoped Topology ContDiff

namespace HotSpots.ClassicalPDE

variable {d : ℕ}

theorem laplacian_translate {v : Space d → ℝ} {x : Space d} :
    (Δ (fun z => v (x + z))) 0 = (Δ v) x := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun (Fin d) ℝ),
    laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun (Fin d) ℝ)]
  apply Finset.sum_congr rfl
  intro i _
  rw [iteratedFDeriv_comp_add_left]
  simp

theorem simultaneous_laplacian {v : Space d → ℝ} {x y a : Space d} {ε : ℝ}
    (hvx : ContDiffAt ℝ 2 v x) (hvy : ContDiffAt ℝ 2 v y) :
    (Δ (fun z => v (x + z) - v (y + z) -
      ε * (radiusSquare a (x + z) + radiusSquare a (y + z)))) 0 =
      (Δ v) x - (Δ v) y - ε * (4 * d) := by
  have hx : ContDiffAt ℝ 2 (fun z => v (x + z)) 0 :=
    (show ContDiffAt ℝ 2 v (x + 0) by simpa using hvx).comp 0
      (contDiffAt_const.add contDiffAt_id)
  have hy : ContDiffAt ℝ 2 (fun z => v (y + z)) 0 :=
    (show ContDiffAt ℝ 2 v (y + 0) by simpa using hvy).comp 0
      (contDiffAt_const.add contDiffAt_id)
  have hrx : ContDiffAt ℝ 2 (fun z => radiusSquare a (x + z)) 0 :=
    (radiusSquare_smooth a).contDiffAt.of_le (by decide) |>.comp 0
      (contDiffAt_const.add contDiffAt_id)
  have hry : ContDiffAt ℝ 2 (fun z => radiusSquare a (y + z)) 0 :=
    (radiusSquare_smooth a).contDiffAt.of_le (by decide) |>.comp 0
      (contDiffAt_const.add contDiffAt_id)
  change (Δ ((fun z => v (x + z)) - (fun z => v (y + z)) -
    ε • ((fun z => radiusSquare a (x + z)) + (fun z => radiusSquare a (y + z))))) 0 = _
  have hmain := (hx.sub hy).laplacian_sub ((hrx.add hry).const_smul ε)
  have hleft : (Δ (fun z => v (x + z) - v (y + z))) 0 =
      (Δ (fun z => v (x + z))) 0 - (Δ (fun z => v (y + z))) 0 := by
    rw [show (fun z => v (x + z) - v (y + z)) =
      (fun z => v (x + z)) - (fun z => v (y + z)) by rfl]
    exact hx.laplacian_sub hy
  have hright : (Δ (fun z => ε *
      (radiusSquare a (x + z) + radiusSquare a (y + z)))) 0 =
      ε * (Δ (fun z => radiusSquare a (x + z) + radiusSquare a (y + z))) 0 := by
    rw [show (fun z => ε * (radiusSquare a (x + z) + radiusSquare a (y + z))) =
      ε • ((fun z => radiusSquare a (x + z)) + (fun z => radiusSquare a (y + z))) by rfl]
    exact laplacian_smul ε (hrx.add hry)
  have hadd : (Δ (fun z => radiusSquare a (x + z) + radiusSquare a (y + z))) 0 =
      (Δ (fun z => radiusSquare a (x + z))) 0 +
        (Δ (fun z => radiusSquare a (y + z))) 0 := by
    rw [show (fun z => radiusSquare a (x + z) + radiusSquare a (y + z)) =
      (fun z => radiusSquare a (x + z)) + (fun z => radiusSquare a (y + z)) by rfl]
    exact hrx.laplacian_add hry
  change (Δ ((fun z => v (x + z)) - (fun z => v (y + z)) -
    ε • ((fun z => radiusSquare a (x + z)) + (fun z => radiusSquare a (y + z))))) 0 = _ at hmain
  rw [hmain, hleft]
  have hright' : (Δ (fun z => ε •
      (radiusSquare a (x + z) + radiusSquare a (y + z)))) 0 =
      ε * (Δ (fun z => radiusSquare a (x + z) + radiusSquare a (y + z))) 0 := by
    simpa only [smul_eq_mul] using hright
  rw [hright', hadd, laplacian_translate, laplacian_translate,
    laplacian_translate, laplacian_translate, radiusSquare_laplacian,
    radiusSquare_laplacian]
  ring

theorem fderiv_norm_apply {z v : Space d} (hz : z ≠ 0) :
    (fderiv ℝ (fun w : Space d => ‖w‖) z) v = ‖z‖⁻¹ * inner ℝ z v := by
  have hline : HasDerivAt (fun t : ℝ => z + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z
  have hsq := hline.norm_sq
  have hn2 : ‖z‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hz)
  have hn2' : ‖z + (0 : ℝ) • v‖ ^ 2 ≠ 0 := by simpa using hn2
  have hsqrt := hsq.sqrt hn2'
  have hnorm : HasDerivAt (fun t : ℝ => ‖z + t • v‖)
      (‖z‖⁻¹ * inner ℝ z v) 0 := by
    convert hsqrt using 1
    · funext t
      rw [Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg (z + t • v))]
    · simp only [zero_smul, add_zero, Real.sqrt_sq_eq_abs,
        abs_of_nonneg (norm_nonneg z)]
      field_simp
  have hdiff : DifferentiableAt ℝ (fun w : Space d => ‖w‖) z :=
    (contDiffAt_norm (n := 1) ℝ hz).differentiableAt (by norm_num)
  have hdiff' : DifferentiableAt ℝ (fun w : Space d => ‖w‖) (z + (0 : ℝ) • v) := by
    simpa using hdiff
  have hcomp := hdiff'.hasFDerivAt.comp_hasDerivAt 0 hline
  have he₁ := hcomp.deriv
  have he₂ := hnorm.deriv
  have hfun : ((fun w : Space d => ‖w‖) ∘ (fun t : ℝ => z + t • v)) =
      (fun t : ℝ => ‖z + t • v‖) := rfl
  rw [hfun] at he₁
  simpa only [zero_smul, add_zero] using he₁.symm.trans he₂

theorem gradient_norm_sub {x y : Space d} (hxy : x ≠ y) :
    gradient (fun z => ‖z - y‖) x = ‖x - y‖⁻¹ • (x - y) := by
  have hs : x - y ≠ 0 := sub_ne_zero.mpr hxy
  rw [show (fun z : Space d => ‖z - y‖) =
    (fun w : Space d => ‖w‖) ∘ (fun z : Space d => z - y) by rfl]
  apply ext_inner_right ℝ
  intro w
  rw [inner_gradient_left]
  have hsub : HasFDerivAt (fun z : Space d => z - y) (ContinuousLinearMap.id ℝ _) x := by
    simpa using (hasFDerivAt_id x).sub_const y
  have hnorm := (contDiffAt_norm (n := 1) ℝ hs).differentiableAt (by norm_num)
  rw [(hnorm.hasFDerivAt.comp x hsub).fderiv,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]
  rw [fderiv_norm_apply hs, real_inner_smul_left]

end HotSpots.ClassicalPDE
