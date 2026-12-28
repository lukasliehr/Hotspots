import HotSpots.Sobolev.Dirichlet.DirichletSpace

/-! The exact slab coercive bound for compact tests, obtained by testing
against a coordinate times the test and integrating a pointwise square. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open MeasureTheory Set Filter
open scoped Topology ContDiff

namespace HotSpots.Dirichlet
variable {d : ℕ} {D : Set (Space d)} {R : ℝ}

theorem compact_test_coercivity (ho : IsOpen D) (hR : 0 < R) (e : Space d) (he : ‖e‖ = 1)
    (hslab : ∀ x ∈ D, |inner ℝ e x| ≤ R) (φ : Sobolev.Test D) :
    (∫ x in D, φ x ^ 2) ≤ 4 * R ^ 2 * ∫ x in D, ‖gradient φ x‖ ^ 2 := by
  let l := innerSL ℝ e
  let ψ : Space d → ℝ := fun x => l x * φ x
  have hψ : ContDiff ℝ ∞ ψ := l.contDiff.mul φ.smooth
  have hcψ : HasCompactSupport ψ := φ.compact.mul_left
  have hsψ : tsupport ψ ⊆ D := tsupport_mul_subset_right.trans φ.supported
  have hee : inner ℝ e e = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  have hψd (x : Space d) : (fderiv ℝ ψ x) e = φ x + l x * inner ℝ (gradient φ x) e := by
    change (fderiv ℝ (fun y => l y * φ y) x) e = _
    rw [fderiv_fun_mul l.differentiableAt (φ.smooth.differentiable (by simp) x),
      l.hasFDerivAt.fderiv]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
    change l x * (fderiv ℝ φ x) e + φ x * inner ℝ e e = _
    rw [hee, mul_one, ← inner_gradient_left]
    ring
  have hgrad : HasH1Gradient D φ (gradient φ) := hasH1Gradient_test φ.smooth φ.compact
  have hI : Integrable (fun x => φ x ^ 2) (volume.restrict D) := by
    simpa only [Real.norm_eq_abs, sq_abs] using hgrad.1.norm.integrable_sq
  have hE : Integrable (fun x => ‖gradient φ x‖ ^ 2) (volume.restrict D) :=
    hgrad.2.1.norm.integrable_sq
  let j : Space d → ℝ := fun x => φ x * l x * inner ℝ (gradient φ x) e
  have hJ : Integrable j (volume.restrict D) := by
    exact ((φ.smooth.continuous.mul l.continuous).mul
      ((continuous_gradient (φ.smooth.of_le (by simp))).inner continuous_const)).integrable_of_hasCompactSupport
        (φ.compact.mul_right.mul_right)
  have hweak := hgrad.2.2 ψ hψ hcψ hsψ e
  simp_rw [hψd] at hweak
  have hleft : (∫ x in D, φ x * (φ x + l x * inner ℝ (gradient φ x) e)) =
      (∫ x in D, φ x ^ 2) + ∫ x in D, j x := by
    rw [← integral_add hI hJ]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by dsimp [j]; ring
  have hright : (∫ x in D, inner ℝ (gradient φ x) e * ψ x) = ∫ x in D, j x := by
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by dsimp [ψ, j]; ring
  rw [hleft, hright] at hweak
  have hpoint : ∀ᵐ x ∂volume.restrict D,
      (-2 : ℝ) * j x ≤ (φ x ^ 2) / 2 + (2 * R ^ 2) * ‖gradient φ x‖ ^ 2 := by
    filter_upwards [ae_restrict_mem ho.measurableSet] with x hx
    have hcoord : |l x| ≤ R := hslab x hx
    have hcomp : |inner ℝ (gradient φ x) e| ≤ ‖gradient φ x‖ := by
      simpa only [he, mul_one] using abs_real_inner_le_norm (gradient φ x) e
    have hab : |l x * inner ℝ (gradient φ x) e| ≤ R * ‖gradient φ x‖ := by
      rw [abs_mul]
      exact mul_le_mul hcoord hcomp (abs_nonneg _) hR.le
    have hsq := (sq_le_sq₀ (abs_nonneg _) (mul_nonneg hR.le (norm_nonneg _))).mpr hab
    rw [sq_abs, mul_pow] at hsq
    have hpos := sq_nonneg (φ x + 2 * (l x * inner ℝ (gradient φ x) e))
    dsimp [j]
    nlinarith
  have hm := integral_mono_ae (hJ.const_mul (-2)) ((hI.div_const 2).add (hE.const_mul (2 * R ^ 2))) hpoint
  simp only [Pi.add_apply] at hm
  rw [integral_const_mul, integral_add (hI.div_const 2) (hE.const_mul (2 * R ^ 2)),
    integral_div, integral_const_mul] at hm
  linarith

end HotSpots.Dirichlet
