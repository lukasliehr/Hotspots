import HotSpots.Barrel.HeatLift.CompactWeakDivergence
import HotSpots.Regularity.SmoothHeat.ClassicalWeightedDivergence
import HotSpots.Sobolev.Calculus.BoundedC1Chain
import HotSpots.Core.SpectralGap.VarianceSmoothDensity
import HotSpots.Sobolev.Approximation.LipschitzWeakGradient
import HotSpots.Regularity.BoundaryH2.WeakPartialC1Multiplier
import HotSpots.Barrel.OuterTrace.BarrelExponentialCalculus
import HotSpots.Heat.Gradient.QuadraticParabolicBarrier

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Metric Filter Laplacian InnerProductSpace
open scoped Topology ContDiff NNReal

namespace HotSpots
open ClassicalPDE

variable {d : ℕ} {D F : Set (Space d)} {U w h : Space d → ℝ}
  {b H : Space d → Space d} {K : ℝ≥0}

theorem lipschitz_exp_neg_hasH1Gradient
    (hD : IsBoundedConvexDomain D) (hU : LipschitzOnWith K U D) :
    HasH1Gradient D (fun x => Real.exp (-U x))
      (fun x => -Real.exp (-U x) • gradient U x) := by
  have hUG := LipschitzAnalysis.hasH1Gradient_of_lipschitzOn_bounded hD.2.1 hD.2.2.1 hU
  obtain ⟨g, hg, he⟩ := hU.extend_real
  obtain ⟨C, hC⟩ := (hD.2.2.1.isCompact_closure.image hg.continuous).isBounded.exists_norm_le
  let R : ℝ := max C 0 + 1
  have hR : 0 < R := by dsimp [R]; linarith [le_max_right C 0]
  let η : ContDiffBump (0 : ℝ) := ⟨R, R + 1, hR, by linarith⟩
  let q : ℝ → ℝ := fun t => η t * Real.exp (-t)
  have hq : ContDiff ℝ 1 q := by
    change ContDiff ℝ 1 (fun t : ℝ => η t * Real.exp (-t))
    exact η.contDiff.mul contDiff_id.neg.exp
  have hqc : HasCompactSupport q := η.hasCompactSupport.mul_right
  obtain ⟨Cq, hCq⟩ := hqc.deriv.exists_bound_of_continuous (hq.continuous_deriv le_rfl)
  let L : ℝ≥0 := ⟨max Cq 0, le_max_right Cq 0⟩
  have hdq (t : ℝ) : ‖deriv q t‖ ≤ L :=
    (hCq t).trans (show Cq ≤ max Cq 0 from le_max_left _ _)
  have hchain := hUG.comp_bounded_c1 hD.2.1 hD.2.2.1 hD.2.2.2 hD.1 hq hdq
  apply hchain.congr
  · filter_upwards [ae_restrict_mem hD.2.1.measurableSet] with x hx
    have hCU : ‖U x‖ ≤ C := by
      rw [he hx]
      exact hC _ (mem_image_of_mem g (subset_closure hx))
    have hball : U x ∈ ball (0 : ℝ) R := by
      rw [mem_ball, Real.dist_eq, sub_zero]
      dsimp [R]
      rw [Real.norm_eq_abs] at hCU
      linarith [le_max_left C 0]
    have hlocal : (η : ℝ → ℝ) =ᶠ[nhds (U x)] 1 := η.eventuallyEq_one_of_mem_ball hball
    have hval : η (U x) = 1 := hlocal.eq_of_nhds
    change q (U x) = Real.exp (-U x)
    simp only [q, hval, one_mul]
  · filter_upwards [ae_restrict_mem hD.2.1.measurableSet] with x hx
    have hCU : ‖U x‖ ≤ C := by
      rw [he hx]
      exact hC _ (mem_image_of_mem g (subset_closure hx))
    have hball : U x ∈ ball (0 : ℝ) R := by
      rw [mem_ball, Real.dist_eq, sub_zero]
      dsimp [R]
      rw [Real.norm_eq_abs] at hCU
      linarith [le_max_left C 0]
    have hlocal : (η : ℝ → ℝ) =ᶠ[nhds (U x)] 1 := η.eventuallyEq_one_of_mem_ball hball
    change deriv q (U x) • gradient U x = -Real.exp (-U x) • gradient U x
    have hlocalq : q =ᶠ[nhds (U x)] (fun t => Real.exp (-t)) := by
      filter_upwards [hlocal] with t ht
      simp only [q, ht, Pi.one_apply, one_mul]
    have hexp : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-U x)) (U x) := by
      change HasDerivAt (Real.exp ∘ fun t : ℝ => -t) (-Real.exp (-U x)) (U x)
      simpa only [mul_neg, mul_one] using
        (Real.hasDerivAt_exp (-U x)).comp (U x) (hasDerivAt_neg (U x))
    rw [(hlocalq.deriv_eq).trans hexp.deriv]

theorem compact_weighted_green
    {w h : Space d → ℝ} {b H : Space d → Space d} {F : Set (Space d)}
    (hD : IsBoundedConvexDomain D)
    (hw : HasH1Gradient D w (fun x => -w x • b x))
    {psi : Space d → ℝ} (hpsi : ContDiff ℝ 2 psi)
    (hF : IsCompact F) (hFD : F ⊆ D) (hh : HasH1Gradient D h H)
    (hz : ∀ᵐ x ∂volume.restrict D, x ∉ F → h x = 0) :
    (∫ x in D, w x * inner ℝ (gradient psi x) (H x)) =
      ∫ x in D, w x * (-(Δ psi) x + inner ℝ (b x) (gradient psi x)) * h x := by
  let e : Fin d → Space d := fun i => EuclideanSpace.single i 1
  let eta : Fin d → Space d → ℝ := fun i x => gradient psi x i
  let V : Space d → Space d := fun x => w x • gradient psi x
  let g : Fin d → Space d → ℝ := fun i x =>
    eta i x * inner ℝ (-w x • b x) (e i) + fderiv ℝ (eta i) x (e i) * w x
  have hgrad : ContDiff ℝ 1 (gradient psi) :=
    (InnerProductSpace.toDual ℝ (Space d)).symm.contDiff.comp
      (hpsi.fderiv_right (by norm_num))
  have heta (i : Fin d) : ContDiff ℝ 1 (eta i) := by
    exact coordinate_component_contDiff hgrad i
  have hV (i : Fin d) : HasWeakPartial D (e i) (fun x => V x i) (g i) := by
    obtain ⟨C, hC⟩ := hD.2.2.1.isCompact_closure.exists_bound_of_continuousOn
      (heta i).continuous.continuousOn
    obtain ⟨B, hB⟩ := hD.2.2.1.isCompact_closure.exists_bound_of_continuousOn
      (continuous_gradient (heta i)).continuousOn
    have hCae : ∀ᵐ x ∂volume.restrict D, ‖eta i x‖ ≤ C :=
      (ae_restrict_mem hD.2.1.measurableSet).mono fun x hx => hC x (subset_closure hx)
    have hBae : ∀ᵐ x ∂volume.restrict D, ‖gradient (eta i) x‖ ≤ B :=
      (ae_restrict_mem hD.2.1.measurableSet).mono fun x hx => hB x (subset_closure hx)
    have hp := (hw.weakPartial (e i)).c1_mul hD.2.1 hD.2.2.1 hD.2.2.2 hD.1
      (heta i).contDiffOn hCae hBae
    apply hp.congr
    · exact Eventually.of_forall fun x => by
        change gradient psi x i * w x = w x * gradient psi x i
        rw [mul_comm]
    · exact EventuallyEq.rfl
  have hdiv := compact_weak_divergence hD hF hFD hh hz hV
  have hsum (x : Space d) : (∑ i : Fin d, g i x) =
      w x * ((Δ psi) x - inner ℝ (b x) (gradient psi x)) := by
    have hfirst : (∑ i : Fin d, eta i x * inner ℝ (-w x • b x) (e i)) =
        -w x * inner ℝ (b x) (gradient psi x) := by
      calc
        _ = -w x * ∑ i : Fin d,
            inner ℝ (e i) (b x) * fderiv ℝ psi x (e i) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          change gradient psi x i * inner ℝ (-w x • b x) (e i) =
            -w x * (inner ℝ (e i) (b x) * fderiv ℝ psi x (e i))
          rw [real_inner_smul_left, gradient_coordinate]
          unfold directional
          rw [real_inner_comm (b x) (e i)]
          ring
        _ = _ := by rw [coordinate_gradient_pairing]
    have hsecond : (∑ i : Fin d, fderiv ℝ (eta i) x (e i) * w x) =
        w x * (Δ psi) x := by
      calc
        _ = (∑ i : Fin d, fderiv ℝ (eta i) x (e i)) * w x := by
          rw [Finset.sum_mul]
        _ = coordinateDivergence (gradient psi) x * w x := rfl
        _ = (Δ psi) x * w x := by rw [coordinateDivergence_gradient hpsi]
        _ = _ := by rw [mul_comm]
    simp only [g, Finset.sum_add_distrib]
    rw [hfirst, hsecond]
    ring
  calc
    (∫ x in D, w x * inner ℝ (gradient psi x) (H x)) =
        ∫ x in D, inner ℝ (V x) (H x) := by
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by simp only [V, real_inner_smul_left]
    _ = -(∫ x in D, (∑ i : Fin d, g i x) * h x) := hdiv
    _ = ∫ x in D, -((∑ i : Fin d, g i x) * h x) := by rw [integral_neg]
    _ = ∫ x in D, w x * (-(Δ psi) x + inner ℝ (b x) (gradient psi x)) * h x := by
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by
        change -((∑ i : Fin d, g i x) * h x) =
          w x * (-(Δ psi) x + inner ℝ (b x) (gradient psi x)) * h x
        rw [hsum x]
        ring
  all_goals rfl

/-- A Lipschitz potential on a bounded convex domain has a measurable bounded
weak gradient, its exponential density is an actual weak pair, and compactly
supported actual graph functions satisfy the local weighted Green identity. -/
theorem weighted_local_green
    (hD : IsBoundedConvexDomain D) (hU : LipschitzOnWith K U D) :
    ∃ bU : Space d → Space d,
      Measurable bU ∧
      (∀ᵐ x ∂volume.restrict D, ‖bU x‖ ≤ (K : ℝ)) ∧
      HasH1Gradient D U bU ∧
      HasH1Gradient D (fun x => Real.exp (-U x))
        (fun x => -Real.exp (-U x) • bU x) ∧
      ∀ (psi : Space d → ℝ), ContDiff ℝ ∞ psi →
        ∀ {F : Set (Space d)} {h : Space d → ℝ} {H : Space d → Space d},
          IsCompact F → F ⊆ D → HasH1Gradient D h H →
          (∀ᵐ x ∂volume.restrict D, x ∉ F → h x = 0) →
          (∫ x in D, Real.exp (-U x) * inner ℝ (gradient psi x) (H x)) =
            ∫ x in D, Real.exp (-U x) *
              (-(Δ psi) x + inner ℝ (bU x) (gradient psi x)) * h x := by
  have hUG := LipschitzAnalysis.hasH1Gradient_of_lipschitzOn_bounded
    hD.2.1 hD.2.2.1 hU
  have hbound : ∀ᵐ x ∂volume.restrict D, ‖gradient U x‖ ≤ (K : ℝ) := by
    filter_upwards [ae_restrict_mem hD.2.1.measurableSet] with x hx
    exact LipschitzAnalysis.norm_gradient_le_on hD.2.1 hU hx
  have hw := lipschitz_exp_neg_hasH1Gradient hD hU
  refine ⟨gradient U, LipschitzAnalysis.measurable_gradient U, hbound, hUG, hw, ?_⟩
  intro psi hpsi F h H hF hFD hh hz
  exact compact_weighted_green hD hw
    (hpsi.of_le (show (2 : ℕ∞) ≤ ∞ from mod_cast le_top)) hF hFD hh hz

def centeredExponential (a : Space d) (k : ℝ) (x : Space d) : ℝ :=
  Barrel.radialExponential 0 k (x - a)

theorem centeredExponential_contDiff (a : Space d) (k : ℝ) :
    ContDiff ℝ ∞ (centeredExponential a k) :=
  (Barrel.radialExponential_contDiff 0 k).comp (contDiff_id.sub contDiff_const)

theorem centeredExponential_gradient (a x : Space d) (k : ℝ) :
    gradient (centeredExponential a k) x =
      (-2 * k * centeredExponential a k x) • (x - a) := by
  have he := ((Barrel.radialExponential_contDiff (p := d) 0 k).differentiable
    (by simp) (x - a)).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const a)
  apply ext_inner_right ℝ
  intro v
  rw [inner_gradient_left]
  change fderiv ℝ (Barrel.radialExponential 0 k ∘ fun y : Space d => id y - a) x v = _
  rw [he.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    ← inner_gradient_left, Barrel.radialExponential_gradient, real_inner_smul_left]
  simp only [centeredExponential, real_inner_smul_left]

theorem coordinateDivergence_sub_const (a x : Space d) :
    coordinateDivergence (fun y : Space d => y - a) x = (d : ℝ) := by
  have he (i : Fin d) :
      fderiv ℝ (fun y : Space d => (y - a) i) x (EuclideanSpace.single i 1) = 1 := by
    let proj : Space d →L[ℝ] ℝ := PiLp.proj (p := 2) (fun _ : Fin d => ℝ) i
    have hh : HasFDerivAt (fun y : Space d => y i) proj x := proj.hasFDerivAt
    have hh' := hh.sub_const (a i)
    have hfun : (fun y : Space d => (y - a) i) = fun y => y i - a i := by
      funext y
      rfl
    rw [hfun, hh'.fderiv]
    simp [proj]
  simp only [coordinateDivergence, he, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]

theorem centeredExponential_laplacian (a x : Space d) (k : ℝ) :
    (Δ (centeredExponential a k)) x =
      (-2 * k * d + 4 * k ^ 2 * ‖x - a‖ ^ 2) * centeredExponential a k x := by
  have hC2 : ContDiff ℝ 2 (centeredExponential a k) :=
    (centeredExponential_contDiff a k).of_le (by decide)
  have hs : ContDiff ℝ 1 (fun y : Space d => -2 * k * centeredExponential a k y) :=
    contDiff_const.mul ((centeredExponential_contDiff a k).of_le (by simp))
  have hg : gradient (centeredExponential a k) =
      (fun y : Space d => (-2 * k * centeredExponential a k y) • (y - a)) :=
    funext fun y => centeredExponential_gradient a y k
  rw [← coordinateDivergence_gradient hC2 x, hg,
    coordinateDivergence_smul (V := fun y : Space d => y - a) hs
      (contDiff_id.sub contDiff_const),
    coordinateDivergence_sub_const, Barrel.gradient_scalar_multiple
      ((centeredExponential_contDiff a k).differentiable (by simp)),
    centeredExponential_gradient, real_inner_smul_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq]
  ring

def exponentialBallBarrier (a : Space d) (R k delta : ℝ) : Space d → ℝ :=
  delta • (centeredExponential a k - fun _ => Real.exp (-k * R ^ 2))

theorem exponentialBallBarrier_contDiff (a : Space d) (R k delta : ℝ) :
    ContDiff ℝ ∞ (exponentialBallBarrier a R k delta) :=
  ((centeredExponential_contDiff a k).sub contDiff_const).const_smul delta

theorem exponentialBallBarrier_gradient (a x : Space d) (R k delta : ℝ) :
    gradient (exponentialBallBarrier a R k delta) x =
      (-2 * k * delta * centeredExponential a k x) • (x - a) := by
  have hs : Differentiable ℝ
      (centeredExponential a k - fun _ : Space d => Real.exp (-k * R ^ 2)) :=
    ((centeredExponential_contDiff a k).sub contDiff_const).differentiable (by simp)
  have hgsub : gradient
      (centeredExponential a k - fun _ : Space d => Real.exp (-k * R ^ 2)) x =
        gradient (centeredExponential a k) x := by
    unfold gradient
    rw [fderiv_sub ((centeredExponential_contDiff a k).differentiable (by simp) x)
      (by fun_prop), fderiv_const_apply, sub_zero]
  rw [exponentialBallBarrier]
  change gradient (fun y => delta *
    (centeredExponential a k - fun _ : Space d => Real.exp (-k * R ^ 2)) y) x = _
  rw [Barrel.gradient_scalar_multiple hs delta, hgsub,
    centeredExponential_gradient, smul_smul]
  congr 1
  ring

theorem exponentialBallBarrier_laplacian (a x : Space d) (R k delta : ℝ) :
    (Δ (exponentialBallBarrier a R k delta)) x =
      delta * (-2 * k * d + 4 * k ^ 2 * ‖x - a‖ ^ 2) *
        centeredExponential a k x := by
  have hc : ContDiffAt ℝ 2 (centeredExponential a k) x :=
    ((centeredExponential_contDiff a k).of_le (by decide)).contDiffAt
  have hs : ContDiffAt ℝ 2
      (centeredExponential a k - fun _ : Space d => Real.exp (-k * R ^ 2)) x :=
    hc.sub contDiffAt_const
  change (Δ (delta •
    (centeredExponential a k - fun _ : Space d => Real.exp (-k * R ^ 2)))) x = _
  rw [laplacian_smul delta hs, hc.laplacian_sub contDiffAt_const,
    laplacian_const, centeredExponential_laplacian]
  simp only [Pi.zero_apply, sub_zero, smul_eq_mul]
  ring

theorem exponentialBallBarrier_drift (a x b : Space d) (R k delta : ℝ) :
    -(Δ (exponentialBallBarrier a R k delta)) x +
        inner ℝ b (gradient (exponentialBallBarrier a R k delta) x) =
      2 * k * delta * centeredExponential a k x *
        ((d : ℝ) - 2 * k * ‖x - a‖ ^ 2 - inner ℝ b (x - a)) := by
  rw [exponentialBallBarrier_laplacian, exponentialBallBarrier_gradient,
    real_inner_smul_right]
  ring

def ballBarrierRate (d : ℕ) (K : ℝ≥0) (r R : ℝ) : ℝ :=
  ((d : ℝ) + (K : ℝ) * R + 1) / (2 * r ^ 2)

theorem ballBarrierRate_pos (hd : 0 < d) {K : ℝ≥0} {r R : ℝ}
    (hr : 0 < r) (hR : 0 < R) : 0 < ballBarrierRate d K r R := by
  apply div_pos
  · have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
    positivity
  · positivity

theorem centeredExponential_eq (a x : Space d) (k : ℝ) :
    centeredExponential a k x = Real.exp (-k * ‖x - a‖ ^ 2) := by
  unfold centeredExponential Barrel.radialExponential
  congr 1
  ring

theorem exponentialBallBarrier_apply (a x : Space d) (R k delta : ℝ) :
    exponentialBallBarrier a R k delta x =
      delta * (Real.exp (-k * ‖x - a‖ ^ 2) - Real.exp (-k * R ^ 2)) := by
  simp only [exponentialBallBarrier, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
    centeredExponential_eq]

theorem exponentialBallBarrier_lt_delta (a x : Space d) {R k delta : ℝ}
    (hk : 0 ≤ k) (hdelta : 0 < delta) : exponentialBallBarrier a R k delta x < delta := by
  have hex : Real.exp (-k * ‖x - a‖ ^ 2) ≤ 1 := by
    rw [← Real.exp_zero]
    apply Real.exp_le_exp.mpr
    nlinarith [sq_nonneg ‖x - a‖]
  have heR : 0 < Real.exp (-k * R ^ 2) := Real.exp_pos _
  have hdiff : Real.exp (-k * ‖x - a‖ ^ 2) - Real.exp (-k * R ^ 2) < 1 := by
    linarith
  rw [exponentialBallBarrier_apply]
  nlinarith [mul_lt_mul_of_pos_left hdiff hdelta]

theorem exponentialBallBarrier_pos_of_mem_ball (a x : Space d) {R k delta : ℝ}
    (hR : 0 < R) (hk : 0 < k) (hdelta : 0 < delta) (hx : x ∈ ball a R) :
    0 < exponentialBallBarrier a R k delta x := by
  have hnorm : ‖x - a‖ < R := by simpa only [mem_ball, dist_eq_norm] using hx
  have hsquare : ‖x - a‖ ^ 2 < R ^ 2 := by nlinarith [norm_nonneg (x - a)]
  have harg : -k * R ^ 2 < -k * ‖x - a‖ ^ 2 := by nlinarith
  rw [exponentialBallBarrier_apply]
  exact mul_pos hdelta (sub_pos.mpr (Real.exp_lt_exp.mpr harg))

theorem exponentialBallBarrier_nonpos_of_not_mem_ball (a x : Space d) {R k delta : ℝ}
    (hR : 0 < R) (hk : 0 < k) (hdelta : 0 < delta) (hx : x ∉ ball a R) :
    exponentialBallBarrier a R k delta x ≤ 0 := by
  have hnorm : R ≤ ‖x - a‖ := by
    simpa only [mem_ball, dist_eq_norm, not_lt] using hx
  have hsquare : R ^ 2 ≤ ‖x - a‖ ^ 2 := by nlinarith [norm_nonneg (x - a)]
  have harg : -k * ‖x - a‖ ^ 2 ≤ -k * R ^ 2 := by nlinarith
  rw [exponentialBallBarrier_apply]
  exact mul_nonpos_of_nonneg_of_nonpos hdelta.le
    (sub_nonpos.mpr (Real.exp_le_exp.mpr harg))

theorem exponentialBallBarrier_drift_le
    (hd : 0 < d) {D : Set (Space d)} {b : Space d → Space d} {K : ℝ≥0}
    {a : Space d} {r R delta : ℝ} (hr : 0 < r) (hrR : r < R) (hdelta : 0 < delta)
    (hb : ∀ᵐ x ∂volume.restrict D, ‖b x‖ ≤ (K : ℝ)) :
    ∀ᵐ x ∂volume.restrict D,
      r ≤ ‖x - a‖ → ‖x - a‖ ≤ R →
      -(Δ (exponentialBallBarrier a R (ballBarrierRate d K r R) delta)) x +
          inner ℝ (b x)
            (gradient (exponentialBallBarrier a R (ballBarrierRate d K r R) delta) x) ≤
        -2 * ballBarrierRate d K r R * delta *
          Real.exp (-ballBarrierRate d K r R * ‖x - a‖ ^ 2) ∧
      -2 * ballBarrierRate d K r R * delta *
          Real.exp (-ballBarrierRate d K r R * ‖x - a‖ ^ 2) < 0 := by
  have hR : 0 < R := hr.trans hrR
  have hk : 0 < ballBarrierRate d K r R := ballBarrierRate_pos hd hr hR
  filter_upwards [hb] with x hbx
  intro hl hu
  have hprod : ‖b x‖ * ‖x - a‖ ≤ (K : ℝ) * R :=
    mul_le_mul hbx hu (norm_nonneg _) K.coe_nonneg
  have hi : -((K : ℝ) * R) ≤ inner ℝ (b x) (x - a) :=
    neg_le_of_abs_le ((abs_real_inner_le_norm _ _).trans hprod)
  have hrate : 2 * ballBarrierRate d K r R * r ^ 2 =
      (d : ℝ) + (K : ℝ) * R + 1 := by
    dsimp only [ballBarrierRate]
    field_simp [hr.ne']
  have hsquare : r ^ 2 ≤ ‖x - a‖ ^ 2 := by
    nlinarith [norm_nonneg (x - a)]
  have hfactor : (d : ℝ) - 2 * ballBarrierRate d K r R * ‖x - a‖ ^ 2 -
      inner ℝ (b x) (x - a) ≤ -1 := by
    have hscale : 2 * ballBarrierRate d K r R * r ^ 2 ≤
        2 * ballBarrierRate d K r R * ‖x - a‖ ^ 2 := by nlinarith
    linarith
  have hpref : 0 < 2 * ballBarrierRate d K r R * delta *
      Real.exp (-ballBarrierRate d K r R * ‖x - a‖ ^ 2) := by positivity
  rw [exponentialBallBarrier_drift, centeredExponential_eq]
  constructor
  · have hm := mul_le_mul_of_nonneg_left hfactor hpref.le
    have heq :
        (2 * ballBarrierRate d K r R * delta *
          Real.exp (-ballBarrierRate d K r R * ‖x - a‖ ^ 2)) * (-1) =
        -2 * ballBarrierRate d K r R * delta *
          Real.exp (-ballBarrierRate d K r R * ‖x - a‖ ^ 2) := by ring
    exact hm.trans_eq heq
  · nlinarith [hpref]

theorem exponential_ball_barrier
    (hd : 0 < d) {D : Set (Space d)} {b : Space d → Space d} {K : ℝ≥0}
    {a : Space d} {r R delta : ℝ} (hr : 0 < r) (hrR : r < R) (hdelta : 0 < delta)
    (_hball : closedBall a R ⊆ D)
    (hb : ∀ᵐ x ∂volume.restrict D, ‖b x‖ ≤ (K : ℝ)) :
    let k := ballBarrierRate d K r R
    let psi := exponentialBallBarrier a R k delta
    0 < k ∧ ContDiff ℝ ∞ psi ∧
      (∀ x, psi x = delta *
        (Real.exp (-k * ‖x - a‖ ^ 2) - Real.exp (-k * R ^ 2))) ∧
      (∀ x, psi x < delta) ∧
      (∀ x ∈ ball a R, 0 < psi x) ∧
      (∀ x ∉ ball a R, psi x ≤ 0) ∧
      (∀ᵐ x ∂volume.restrict D, r ≤ ‖x - a‖ → ‖x - a‖ ≤ R →
        -(Δ psi) x + inner ℝ (b x) (gradient psi x) ≤
          -2 * k * delta * Real.exp (-k * ‖x - a‖ ^ 2) ∧
        -2 * k * delta * Real.exp (-k * ‖x - a‖ ^ 2) < 0) := by
  dsimp only
  have hR : 0 < R := hr.trans hrR
  have hk : 0 < ballBarrierRate d K r R := ballBarrierRate_pos hd hr hR
  exact ⟨hk, exponentialBallBarrier_contDiff _ _ _ _,
    fun x => exponentialBallBarrier_apply a x R (ballBarrierRate d K r R) delta,
    fun x => exponentialBallBarrier_lt_delta a x hk.le hdelta,
    fun x hx => exponentialBallBarrier_pos_of_mem_ball a x hR hk hdelta hx,
    fun x hx => exponentialBallBarrier_nonpos_of_not_mem_ball a x hR hk hdelta hx,
    exponentialBallBarrier_drift_le hd hr hrR hdelta hb⟩

end HotSpots
