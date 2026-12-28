import HotSpots.Gaussian.SphereNormalizationDerivative
import HotSpots.Regularity.SmoothHeat.ClassicalWeightedDivergence
import HotSpots.Barrel.OuterTrace.RadialFluxGreen

/-! Radial C2 calculus from the ambient function, including a smooth
one-dimensional profile whose derivative vanishes at zero. -/
noncomputable section
set_option autoImplicit false
open Set Filter Laplacian InnerProductSpace
open scoped Topology ContDiff

namespace HotSpots.Barrel
open SphereAnalysis ClassicalPDE

variable {p : ℕ}

def AmbientRadial (b : Space p → ℝ) : Prop :=
  ∀ w z : Space p, ‖w‖ = ‖z‖ → b w = b z

def canonicalRadialProfile (b : Space p → ℝ) (u : Polar.UnitSphere p) (r : ℝ) : ℝ :=
  b (r • (u : Space p))

theorem canonicalRadialProfile_contDiff {b : Space p → ℝ} (hb : ContDiff ℝ 2 b)
    (u : Polar.UnitSphere p) : ContDiff ℝ 2 (canonicalRadialProfile b u) :=
  hb.comp (contDiff_id.smul contDiff_const)

theorem canonicalRadialProfile_rep {b : Space p → ℝ} (hb : AmbientRadial b)
    (u : Polar.UnitSphere p) (w : Space p) :
    b w = canonicalRadialProfile b u ‖w‖ := by
  apply hb
  rw [norm_smul, Real.norm_eq_abs, abs_norm, sphere_norm, mul_one]

theorem canonicalRadialProfile_even {b : Space p → ℝ} (hb : AmbientRadial b)
    (u : Polar.UnitSphere p) (r : ℝ) :
    canonicalRadialProfile b u (-r) = canonicalRadialProfile b u r := by
  apply hb
  rw [neg_smul, norm_neg]

theorem canonicalRadialProfile_deriv_zero {b : Space p → ℝ}
    (hb : ContDiff ℝ 2 b) (hr : AmbientRadial b) (u : Polar.UnitSphere p) :
    deriv (canonicalRadialProfile b u) 0 = 0 := by
  let B := canonicalRadialProfile b u
  have hd := ((canonicalRadialProfile_contDiff hb u).differentiable (by norm_num) 0).hasDerivAt
  have hdn : HasDerivAt B (deriv B 0) (-0) := by simpa only [neg_zero] using hd
  have hn := hdn.comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
  have he : (fun r => B (-r)) = B :=
    funext (canonicalRadialProfile_even hr u)
  change HasDerivAt (fun r => B (-r)) (deriv B 0 * -1) 0 at hn
  rw [he] at hn
  have hh := hn.unique hd
  dsimp [B] at hh ⊢
  linarith


theorem canonicalRadialProfile_deriv_eq {b : Space p → ℝ} {B : ℝ → ℝ}
    (he : ∀ w, b w = B ‖w‖) (u : Polar.UnitSphere p) {r : ℝ} (hr : 0 < r) :
    deriv B r = deriv (canonicalRadialProfile b u) r := by
  have hg : B =ᶠ[𝓝 r] canonicalRadialProfile b u := by
    filter_upwards [isOpen_Ioi.mem_nhds hr] with s hs
    have hh := he (s • (u : Space p))
    rw [norm_pos_smul hs u] at hh
    exact hh.symm
  exact hg.deriv_eq

theorem radial_gradient_normalize {b : Space p → ℝ} {B : ℝ → ℝ}
    (hB : Differentiable ℝ B) (he : ∀ w, b w = B ‖w‖)
    {w : Space p} (hw : w ≠ 0) :
    gradient b w = deriv B ‖w‖ • normalize w := by
  have h := (hB ‖w‖).hasDerivAt.comp_hasFDerivAt w (norm_hasFDerivAt hw)
  have heq : b = fun z => B ‖z‖ := funext he
  dsimp only [Function.comp_def] at h
  rw [← heq] at h
  apply ext_inner_right ℝ
  intro v
  rw [inner_gradient_left, h.fderiv]
  simp only [ContinuousLinearMap.smul_apply, innerSL_apply_apply, smul_eq_mul,
    SphereAnalysis.normalize, real_inner_smul_left]

theorem radial_gradient_pos_smul {b : Space p → ℝ} {B : ℝ → ℝ}
    (hB : Differentiable ℝ B) (he : ∀ w, b w = B ‖w‖)
    {r : ℝ} (hr : 0 < r) (u : Polar.UnitSphere p) :
    gradient b (r • (u : Space p)) = deriv B r • (u : Space p) := by
  rw [radial_gradient_normalize hB he (pos_smul_ne_zero hr u),
    norm_pos_smul hr u, normalize_pos_smul hr u]

theorem radial_gradient_hasFDerivAt {b : Space p → ℝ} {B : ℝ → ℝ}
    (hB : ContDiff ℝ 2 B) (he : ∀ w, b w = B ‖w‖)
    {r : ℝ} (hr : 0 < r) (u : Polar.UnitSphere p) :
    HasFDerivAt (gradient b)
      ((deriv B r / r) • tangentProjection u +
        (deriv (deriv B) r • innerSL ℝ (u : Space p)).smulRight (u : Space p))
      (r • (u : Space p)) := by
  have hd := (hB.differentiable_deriv_two r).hasDerivAt
  rw [← norm_pos_smul hr u] at hd
  have hn := hd.comp_hasFDerivAt (r • (u : Space p)) (norm_hasFDerivAt_pos_smul hr u)
  have h := hn.smul (normalize_hasFDerivAt_pos_smul hr u)
  simp only [Function.comp_apply, norm_pos_smul hr u, normalize_pos_smul hr u,
    smul_smul, ← div_eq_mul_inv] at h
  apply h.congr_of_eventuallyEq
  have hne : ∀ᶠ w in 𝓝 (r • (u : Space p)), w ≠ 0 :=
    isClosed_singleton.isOpen_compl.mem_nhds (pos_smul_ne_zero hr u)
  filter_upwards [hne] with w hw
  exact radial_gradient_normalize (hB.differentiable (by norm_num)) he hw

theorem laplacian_eq_sum_gradient_differential {b : Space p → ℝ} {w : Space p}
    (hb : ContDiffAt ℝ 2 b w) :
    (Δ b) w = ∑ i : Fin p, inner ℝ
      (fderiv ℝ (gradient b) w (EuclideanSpace.single i 1)) (EuclideanSpace.single i 1) := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis b (EuclideanSpace.basisFun (Fin p) ℝ)]
  apply Finset.sum_congr rfl
  intro i hi
  rw [iteratedFDeriv_two_apply]
  simpa only [EuclideanSpace.basisFun_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    using (gradient_differential_inner hb (EuclideanSpace.single i 1)
      (EuclideanSpace.single i 1)).symm

theorem radial_laplacian_pos_smul {b : Space p → ℝ} {B : ℝ → ℝ}
    (hb : ContDiff ℝ 2 b) (hB : ContDiff ℝ 2 B) (he : ∀ w, b w = B ‖w‖)
    {r : ℝ} (hr : 0 < r) (u : Polar.UnitSphere p) :
    (Δ b) (r • (u : Space p)) = radialLaplacianValue p B r := by
  rw [laplacian_eq_sum_gradient_differential hb.contDiffAt,
    (radial_gradient_hasFDerivAt hB he hr u).fderiv]
  have hs : (∑ i : Fin p, (u : Space p) i ^ 2) = 1 := by
    rw [← EuclideanSpace.real_norm_sq_eq, sphere_norm, one_pow]
  have hi (i : Fin p) :
      inner ℝ (((deriv B r / r) • tangentProjection u +
        (deriv (deriv B) r • innerSL ℝ (u : Space p)).smulRight (u : Space p))
        (EuclideanSpace.single i 1)) (EuclideanSpace.single i 1) =
        (deriv B r / r) * (1 - (u : Space p) i ^ 2) +
          deriv (deriv B) r * (u : Space p) i ^ 2 := by
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, tangentProjection_apply,
      inner_add_left, inner_sub_left, real_inner_smul_left, smul_eq_mul,
      EuclideanSpace.inner_single_right, EuclideanSpace.inner_single_left,
      map_one, one_mul, mul_one, starRingEnd_apply, star_trivial,
      PiLp.smul_apply, PiLp.sub_apply, EuclideanSpace.single_apply, ite_true]
    ring
  simp_rw [hi]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_sub_distrib, hs]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  dsimp [radialLaplacianValue]
  ring

end HotSpots.Barrel
