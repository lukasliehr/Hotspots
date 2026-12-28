import HotSpots.Heat.Gradient.TwoPointCalculus

/-! The strict quadratic two-point barrier and its exact first, time, and
simultaneous spatial derivatives. -/

noncomputable section
set_option autoImplicit false
open Set Filter Laplacian InnerProductSpace
open scoped Topology ContDiff

namespace HotSpots.ClassicalPDE

variable {d : ℕ}

def decayingSlope (ρ L t : ℝ) : ℝ := L * Real.exp (-ρ * t)

def unitDifference (x y : Space d) : Space d := ‖x - y‖⁻¹ • (x - y)

def twoPointBarrier (F : ℝ → Space d → ℝ) (ρ L ε : ℝ) (a : Space d)
    (C t : ℝ) (x y : Space d) : ℝ :=
  F t x - F t y - decayingSlope ρ L t * ‖x - y‖ -
    ε * (radiusSquare a x + radiusSquare a y + C * t)

theorem decayingSlope_nonneg {ρ L t : ℝ} (hL : 0 ≤ L) :
    0 ≤ decayingSlope ρ L t :=
  mul_nonneg hL (Real.exp_pos _).le

theorem decayingSlope_hasDerivAt (ρ L t : ℝ) :
    HasDerivAt (decayingSlope ρ L) (-ρ * decayingSlope ρ L t) t := by
  have h := ((hasDerivAt_id t).const_mul (-ρ)).exp.const_mul L
  refine (h.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [] with s
    simp only [decayingSlope, id_eq]
  · simp only [decayingSlope, id_eq]
    ring

theorem gradient_sub_at {f g : Space d → ℝ} {x : Space d}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    gradient (f - g) x = gradient f x - gradient g x := by
  simp only [gradient, fderiv_sub hf hg, map_sub]

theorem gradient_const_smul_at {f : Space d → ℝ} {x : Space d} (c : ℝ)
    (hf : DifferentiableAt ℝ f x) :
    gradient (c • f) x = c • gradient f x := by
  simp only [gradient, fderiv_const_smul hf, map_smul]

theorem gradient_add_at {f g : Space d → ℝ} {x : Space d}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    gradient (f + g) x = gradient f x + gradient g x := by
  simp only [gradient, fderiv_add hf hg, map_add]

theorem unitDifference_neg (x y : Space d) : unitDifference y x = -unitDifference x y := by
  simp only [unitDifference, norm_sub_rev]
  have h : y - x = -(x - y) := by abel
  rw [h, smul_neg]

theorem twoPointBarrier_differentiable_left {F : ℝ → Space d → ℝ}
    {ρ L ε C t : ℝ} {a x y : Space d} (hxy : x ≠ y)
    (hF : DifferentiableAt ℝ (F t) x) :
    DifferentiableAt ℝ (fun z => twoPointBarrier F ρ L ε a C t z y) x := by
  have hdist : DifferentiableAt ℝ (fun z : Space d => ‖z - y‖) x :=
    ((contDiffAt_norm (n := 1) ℝ (sub_ne_zero.mpr hxy)).differentiableAt
      (by norm_num)).comp x (differentiableAt_id.sub_const y)
  have hr : DifferentiableAt ℝ (radiusSquare a) x :=
    (radiusSquare_smooth a).differentiable (by simp) x
  have he : (fun z => twoPointBarrier F ρ L ε a C t z y) =
      ((F t - fun _ => F t y) -
        decayingSlope ρ L t • (fun z => ‖z - y‖)) -
        ε • (radiusSquare a + fun _ => radiusSquare a y + C * t) := by
    funext z
    simp only [twoPointBarrier, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.add_apply]
    ring
  rw [he]
  exact ((hF.sub (differentiableAt_const _)).sub
    (hdist.const_smul (decayingSlope ρ L t))).sub
      ((hr.add (differentiableAt_const _)).const_smul ε)

theorem twoPointBarrier_differentiable_right {F : ℝ → Space d → ℝ}
    {ρ L ε C t : ℝ} {a x y : Space d} (hxy : x ≠ y)
    (hF : DifferentiableAt ℝ (F t) y) :
    DifferentiableAt ℝ (fun z => twoPointBarrier F ρ L ε a C t x z) y := by
  have hyx : y ≠ x := Ne.symm hxy
  have hdist : DifferentiableAt ℝ (fun z : Space d => ‖x - z‖) y := by
    have he : (fun z : Space d => ‖x - z‖) = fun z => ‖z - x‖ := by
      funext z; exact norm_sub_rev x z
    rw [he]
    exact ((contDiffAt_norm (n := 1) ℝ (sub_ne_zero.mpr hyx)).differentiableAt
      (by norm_num)).comp y (differentiableAt_id.sub_const x)
  have hr : DifferentiableAt ℝ (radiusSquare a) y :=
    (radiusSquare_smooth a).differentiable (by simp) y
  have he : (fun z => twoPointBarrier F ρ L ε a C t x z) =
      (((fun _ => F t x) - F t) -
        decayingSlope ρ L t • (fun z => ‖x - z‖)) -
        ε • ((fun _ => radiusSquare a x) + radiusSquare a + fun _ => C * t) := by
    funext z
    simp only [twoPointBarrier, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.add_apply]
  rw [he]
  exact (((differentiableAt_const _).sub hF).sub
    (hdist.const_smul (decayingSlope ρ L t))).sub
      (((differentiableAt_const _).add hr |>.add
        (differentiableAt_const _)).const_smul ε)

theorem twoPointBarrier_gradient_left {F : ℝ → Space d → ℝ}
    {ρ L ε C t : ℝ} {a x y : Space d} (hxy : x ≠ y)
    (hF : DifferentiableAt ℝ (F t) x) :
    gradient (fun z => twoPointBarrier F ρ L ε a C t z y) x =
      gradient (F t) x - decayingSlope ρ L t • unitDifference x y -
        (ε * 2) • (x - a) := by
  have hdist : DifferentiableAt ℝ (fun z : Space d => ‖z - y‖) x :=
    ((contDiffAt_norm (n := 1) ℝ (sub_ne_zero.mpr hxy)).differentiableAt (by norm_num)).comp x
      (differentiableAt_id.sub_const y)
  have hr : DifferentiableAt ℝ (radiusSquare a) x :=
    (radiusSquare_smooth a).differentiable (by simp) x
  have hconst : DifferentiableAt ℝ (fun _ : Space d =>
      radiusSquare a y + C * t) x := differentiableAt_const _
  have hgradient_const₁ : gradient (fun _ : Space d => F t y) x = 0 := by
    simp only [gradient, fderiv_const_apply, map_zero]
  have hgradient_const₂ :
      gradient (fun _ : Space d => radiusSquare a y + C * t) x = 0 := by
    simp only [gradient, fderiv_const_apply, map_zero]
  have he : (fun z => twoPointBarrier F ρ L ε a C t z y) =
      ((F t - fun _ => F t y) -
        decayingSlope ρ L t • (fun z => ‖z - y‖)) -
        ε • (radiusSquare a + fun _ => radiusSquare a y + C * t) := by
    funext z
    simp only [twoPointBarrier, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.add_apply]
    ring
  rw [he]
  rw [gradient_sub_at
      ((hF.sub (differentiableAt_const _)).sub
        (hdist.const_smul (decayingSlope ρ L t)))
      ((hr.add hconst).const_smul ε),
    gradient_sub_at (hF.sub (differentiableAt_const _))
      (hdist.const_smul (decayingSlope ρ L t)),
    gradient_sub_at hF (differentiableAt_const _),
    gradient_const_smul_at (decayingSlope ρ L t) hdist,
    gradient_const_smul_at ε (hr.add hconst),
    gradient_add_at hr hconst,
    gradient_norm_sub hxy, radiusSquare_gradient]
  rw [hgradient_const₁, hgradient_const₂]
  simp only [sub_zero, add_zero, unitDifference, smul_smul]

theorem twoPointBarrier_gradient_right {F : ℝ → Space d → ℝ}
    {ρ L ε C t : ℝ} {a x y : Space d} (hxy : x ≠ y)
    (hF : DifferentiableAt ℝ (F t) y) :
    gradient (fun z => twoPointBarrier F ρ L ε a C t x z) y =
      -gradient (F t) y + decayingSlope ρ L t • unitDifference x y -
        (ε * 2) • (y - a) := by
  have hyx : y ≠ x := Ne.symm hxy
  have hdist : DifferentiableAt ℝ (fun z : Space d => ‖x - z‖) y := by
    have he : (fun z : Space d => ‖x - z‖) = fun z => ‖z - x‖ := by
      funext z; exact norm_sub_rev x z
    rw [he]
    exact ((contDiffAt_norm (n := 1) ℝ (sub_ne_zero.mpr hyx)).differentiableAt
      (by norm_num)).comp y (differentiableAt_id.sub_const x)
  have hr : DifferentiableAt ℝ (radiusSquare a) y :=
    (radiusSquare_smooth a).differentiable (by simp) y
  have hgradient_const₁ : gradient (fun _ : Space d => F t x) y = 0 := by
    simp only [gradient, fderiv_const_apply, map_zero]
  have hgradient_const₂ : gradient (fun _ : Space d => radiusSquare a x) y = 0 := by
    simp only [gradient, fderiv_const_apply, map_zero]
  have hgradient_const₃ : gradient (fun _ : Space d => C * t) y = 0 := by
    simp only [gradient, fderiv_const_apply, map_zero]
  have he : (fun z => twoPointBarrier F ρ L ε a C t x z) =
      (((fun _ => F t x) - F t) -
        decayingSlope ρ L t • (fun z => ‖x - z‖)) -
        ε • ((fun _ => radiusSquare a x) + radiusSquare a + fun _ => C * t) := by
    funext z
    simp only [twoPointBarrier, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.add_apply]
  rw [he]
  rw [gradient_sub_at
      (((differentiableAt_const _).sub hF).sub
        (hdist.const_smul (decayingSlope ρ L t)))
      (((differentiableAt_const _).add hr |>.add (differentiableAt_const _)).const_smul ε),
    gradient_sub_at ((differentiableAt_const _).sub hF)
      (hdist.const_smul (decayingSlope ρ L t)),
    gradient_sub_at (differentiableAt_const _) hF,
    gradient_const_smul_at (decayingSlope ρ L t) hdist,
    gradient_const_smul_at ε
      ((differentiableAt_const _).add hr |>.add (differentiableAt_const _)),
    gradient_add_at ((differentiableAt_const _).add hr) (differentiableAt_const _),
    gradient_add_at (differentiableAt_const _) hr,
    radiusSquare_gradient]
  have hgd : gradient (fun z : Space d => ‖x - z‖) y = -unitDifference x y := by
    have he : (fun z : Space d => ‖x - z‖) = fun z => ‖z - x‖ := by
      funext z; exact norm_sub_rev x z
    rw [he, gradient_norm_sub hyx]
    simpa only [unitDifference] using unitDifference_neg x y
  rw [hgd]
  rw [hgradient_const₁, hgradient_const₂, hgradient_const₃]
  simp only [zero_sub, smul_neg, sub_neg_eq_add, add_zero, zero_add, smul_smul]

theorem twoPointBarrier_simultaneous_laplacian {F : ℝ → Space d → ℝ}
    {ρ L ε C t : ℝ} {a x y : Space d}
    (hFx : ContDiffAt ℝ 2 (F t) x) (hFy : ContDiffAt ℝ 2 (F t) y) :
    (Δ (fun z => twoPointBarrier F ρ L ε a C t (x + z) (y + z))) 0 =
      (Δ (F t)) x - (Δ (F t)) y - ε * (4 * d) := by
  have he : (fun z => twoPointBarrier F ρ L ε a C t (x + z) (y + z)) =
      fun z => F t (x + z) - F t (y + z) -
        ε * (radiusSquare a (x + z) + radiusSquare a (y + z)) -
        (decayingSlope ρ L t * ‖x - y‖ + ε * (C * t)) := by
    funext z
    simp only [twoPointBarrier]
    have hd : (x + z) - (y + z) = x - y := by abel
    rw [hd]
    ring
  rw [he]
  have hbase := simultaneous_laplacian (a := a) (ε := ε) hFx hFy
  let B : Space d → ℝ := fun z => F t (x + z) - F t (y + z) -
    ε * (radiusSquare a (x + z) + radiusSquare a (y + z))
  have hx : ContDiffAt ℝ 2 (fun z => F t (x + z)) 0 :=
    (show ContDiffAt ℝ 2 (F t) (x + 0) by simpa using hFx).comp 0
      (contDiffAt_const.add contDiffAt_id)
  have hy : ContDiffAt ℝ 2 (fun z => F t (y + z)) 0 :=
    (show ContDiffAt ℝ 2 (F t) (y + 0) by simpa using hFy).comp 0
      (contDiffAt_const.add contDiffAt_id)
  have hrx : ContDiffAt ℝ 2 (fun z => radiusSquare a (x + z)) 0 :=
    (radiusSquare_smooth a).contDiffAt.of_le (by decide) |>.comp 0
      (contDiffAt_const.add contDiffAt_id)
  have hry : ContDiffAt ℝ 2 (fun z => radiusSquare a (y + z)) 0 :=
    (radiusSquare_smooth a).contDiffAt.of_le (by decide) |>.comp 0
      (contDiffAt_const.add contDiffAt_id)
  have hB : ContDiffAt ℝ 2 B 0 := by
    dsimp only [B]
    exact (hx.sub hy).sub ((hrx.add hry).const_smul ε)
  have hdrop : (Δ (B - fun _ =>
      decayingSlope ρ L t * ‖x - y‖ + ε * (C * t)) : Space d → ℝ) 0 =
      (Δ B : Space d → ℝ) 0 := by
    rw [hB.laplacian_sub contDiffAt_const]
    simp
  change (Δ (B - fun _ =>
    decayingSlope ρ L t * ‖x - y‖ + ε * (C * t)) : Space d → ℝ) 0 = _
  rw [hdrop]
  simpa only [B] using hbase

theorem twoPointBarrier_simultaneous_contDiffAt {F : ℝ → Space d → ℝ}
    {ρ L ε C t : ℝ} {a x y : Space d}
    (hFx : ContDiffAt ℝ 2 (F t) x) (hFy : ContDiffAt ℝ 2 (F t) y) :
    ContDiffAt ℝ 2
      (fun z => twoPointBarrier F ρ L ε a C t (x + z) (y + z)) 0 := by
  have hx : ContDiffAt ℝ 2 (fun z => F t (x + z)) 0 :=
    (show ContDiffAt ℝ 2 (F t) (x + 0) by simpa using hFx).comp 0
      (contDiffAt_const.add contDiffAt_id)
  have hy : ContDiffAt ℝ 2 (fun z => F t (y + z)) 0 :=
    (show ContDiffAt ℝ 2 (F t) (y + 0) by simpa using hFy).comp 0
      (contDiffAt_const.add contDiffAt_id)
  have hrx : ContDiffAt ℝ 2 (fun z => radiusSquare a (x + z)) 0 :=
    (radiusSquare_smooth a).contDiffAt.of_le (by decide) |>.comp 0
      (contDiffAt_const.add contDiffAt_id)
  have hry : ContDiffAt ℝ 2 (fun z => radiusSquare a (y + z)) 0 :=
    (radiusSquare_smooth a).contDiffAt.of_le (by decide) |>.comp 0
      (contDiffAt_const.add contDiffAt_id)
  have hsmooth : ContDiffAt ℝ 2 (fun z => F t (x + z) - F t (y + z) -
      ε * (radiusSquare a (x + z) + radiusSquare a (y + z)) -
      (decayingSlope ρ L t * ‖x - y‖ + ε * (C * t))) 0 :=
    ((hx.sub hy).sub ((hrx.add hry).const_smul ε)).sub contDiffAt_const
  convert hsmooth using 1
  funext z
  simp only [twoPointBarrier]
  have hd : (x + z) - (y + z) = x - y := by abel
  rw [hd]
  ring

theorem twoPointBarrier_time {F Ft : ℝ → Space d → ℝ}
    {ρ L ε C t : ℝ} {a x y : Space d}
    (hFx : HasDerivAt (fun τ => F τ x) (Ft t x) t)
    (hFy : HasDerivAt (fun τ => F τ y) (Ft t y) t) :
    HasDerivAt (fun τ => twoPointBarrier F ρ L ε a C τ x y)
      (Ft t x - Ft t y + ρ * decayingSlope ρ L t * ‖x - y‖ - ε * C) t := by
  have hs := (decayingSlope_hasDerivAt ρ L t).mul_const ‖x - y‖
  have ht := (hasDerivAt_id t).const_mul C
  have h := ((hFx.sub hFy).sub hs).sub
    (((hasDerivAt_const t (radiusSquare a x + radiusSquare a y)).add ht).const_mul ε)
  refine (h.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [] with τ
    simp only [twoPointBarrier, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, id_eq]
  · simp only [sub_neg_eq_add, zero_add, mul_one]
    ring

end HotSpots.ClassicalPDE
