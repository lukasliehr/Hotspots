import HotSpots.Regularity.SmoothHeat.ActualNeumannFiniteRealization
import HotSpots.Heat.Continuity.NeumannContinuousJoint
import HotSpots.Heat.Gradient.ConvexParabolicComparison
import HotSpots.Heat.Gradient.TwoPointBarrier
import HotSpots.Barrel.OuterTrace.BarrelExponentialCalculus
import HotSpots.Core.SpectralGap.ProductGaussian
import HotSpots.Core.SpectralGap.GaussianEmpiricalConcentration
import HotSpots.Core.ProductMixing.GaussianBallGeometry
import HotSpots.Heat.Semigroup.NeumannHeatMass
import HotSpots.Core.SpectralGap.ProbabilityOrthogonality
import HotSpots.Heat.Semigroup.TruncationTests

/-! Gaussian density supersolutions for the actual reflecting Ornstein--Uhlenbeck heat. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open MeasureTheory ProbabilityTheory Set Filter Metric Laplacian
open scoped Topology ContDiff NNReal ENNReal BigOperators

namespace HotSpots.GaussianPairing

/-- The variance curve for the free Ornstein--Uhlenbeck heat with drift `-2x`. -/
def varianceFlow (v t : ℝ) : ℝ :=
  1 / 2 + (v - 1 / 2) * Real.exp (-4 * t)

@[simp] theorem varianceFlow_zero (v : ℝ) : varianceFlow v 0 = v := by
  simp [varianceFlow]

theorem varianceFlow_hasDerivAt (v t : ℝ) :
    HasDerivAt (varianceFlow v)
      ((v - 1 / 2) * (Real.exp (-4 * t) * (-4 * 1))) t := by
  have h := ((hasDerivAt_id t).const_mul (-4)).exp.const_mul (v - 1 / 2)
  have hraw := (hasDerivAt_const t (1 / 2 : ℝ)).add h
  refine (hraw.congr_of_eventuallyEq ?_).congr_deriv ?_
  · exact Filter.Eventually.of_forall fun τ => by simp [varianceFlow]
  · simp

theorem varianceFlow_mem_Icc {v t : ℝ} (hv : v ∈ Icc (1 / 2) 1) (ht : 0 ≤ t) :
    varianceFlow v t ∈ Icc (1 / 2) 1 := by
  have he0 : 0 ≤ Real.exp (-4 * t) := Real.exp_pos _ |>.le
  have he1 : Real.exp (-4 * t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hva : 0 ≤ v - 1 / 2 := sub_nonneg.mpr hv.1
  have hmul0 : 0 ≤ (v - 1 / 2) * Real.exp (-4 * t) := mul_nonneg hva he0
  have hmul1 : (v - 1 / 2) * Real.exp (-4 * t) ≤ v - 1 / 2 :=
    mul_le_of_le_one_right hva he1
  constructor
  · change 1 / 2 ≤ 1 / 2 + (v - 1 / 2) * Real.exp (-4 * t)
    exact le_add_of_nonneg_right hmul0
  · calc
      varianceFlow v t ≤ 1 / 2 + (v - 1 / 2) := by
        change 1 / 2 + (v - 1 / 2) * Real.exp (-4 * t) ≤ 1 / 2 + (v - 1 / 2)
        linarith
      _ = v := by ring
      _ ≤ 1 := hv.2

theorem varianceFlow_pos {v t : ℝ} (hv : v ∈ Icc (1 / 2) 1) (ht : 0 ≤ t) :
    0 < varianceFlow v t := lt_of_lt_of_le (by norm_num) (varianceFlow_mem_Icc hv ht).1

/-- Logarithm of the density-ratio amplitude. -/
def logAmplitude (n : ℕ) (R v : ℝ) : ℝ :=
  Real.log (GaussianBall.normalization n R) -
    (n : ℝ) / 2 * Real.log (2 * Real.pi * v)

/-- The radial coefficient in `rho_v / rho_(1/2)`. -/
def radialRate (v : ℝ) : ℝ := 1 / (2 * v) - 1

/-- Ratio between the unconditioned `N(0,v I_n)` density and the normalized
variance-one-half Gaussian density on the ball of radius `R`. -/
def densityRatio (n : ℕ) (R v : ℝ) (x : Space n) : ℝ :=
  Barrel.radialExponential (logAmplitude n R v) (radialRate v) x

theorem densityRatio_pos (n : ℕ) (R v : ℝ) (x : Space n) :
    0 < densityRatio n R v x := by
  exact Real.exp_pos _

theorem densityRatio_contDiff (n : ℕ) (R v : ℝ) :
    ContDiff ℝ ∞ (densityRatio n R v) :=
  Barrel.radialExponential_contDiff _ _

theorem densityRatio_gradient (n : ℕ) (R v : ℝ) (x : Space n) :
    gradient (densityRatio n R v) x =
      (-2 * radialRate v * densityRatio n R v x) • x :=
  Barrel.radialExponential_gradient _ _ _

theorem densityRatio_laplacian (n : ℕ) (R v : ℝ) (x : Space n) :
    (Δ (densityRatio n R v)) x =
      (-2 * radialRate v * n + 4 * radialRate v ^ 2 * ‖x‖ ^ 2) *
        densityRatio n R v x :=
  Barrel.radialExponential_laplacian _ _ _

theorem densityRatio_time_hasDerivAt (n : ℕ) (R : ℝ) {v t : ℝ}
    (hv : v ∈ Icc (1 / 2) 1) (ht : 0 ≤ t) (x : Space n) :
    HasDerivAt (fun τ => densityRatio n R (varianceFlow v τ) x)
      ((-2 * radialRate (varianceFlow v t) * n +
          (4 * radialRate (varianceFlow v t) ^ 2 +
            4 * radialRate (varianceFlow v t)) * ‖x‖ ^ 2) *
        densityRatio n R (varianceFlow v t) x) t := by
  let w := varianceFlow v t
  have hw : 0 < w := varianceFlow_pos hv ht
  have hflow := varianceFlow_hasDerivAt v t
  have hvel : (v - 1 / 2) * (Real.exp (-4 * t) * (-4 * 1)) = 2 - 4 * w := by
    dsimp only [w, varianceFlow]
    ring
  have harg := hflow.const_mul (2 * Real.pi)
  have harg0 : 2 * Real.pi * w ≠ 0 := mul_ne_zero (by positivity) hw.ne'
  have hlog := harg.log (by simpa only [w] using harg0)
  have ha := (hasDerivAt_const t (Real.log (GaussianBall.normalization n R))).sub
    (hlog.const_mul ((n : ℝ) / 2))
  have hden := hflow.const_mul 2
  have hb := (hasDerivAt_const t (1 : ℝ)).div hden
      (show 2 * varianceFlow v t ≠ 0 from mul_ne_zero (by norm_num) (by simpa only [w] using hw.ne'))
    |>.sub_const 1
  have hexponent := ha.sub (hb.mul_const (‖x‖ ^ 2))
  have he := hexponent.exp
  have he' : HasDerivAt (fun τ => densityRatio n R (varianceFlow v τ) x) _ t :=
    he.congr_of_eventuallyEq (Filter.Eventually.of_forall fun τ => by
      simp only [densityRatio, Barrel.radialExponential, logAmplitude, radialRate,
        Pi.sub_apply, Pi.mul_apply, Pi.div_apply, Pi.one_apply])
  apply he'.congr_deriv
  simp only [Pi.sub_apply, Pi.mul_apply, Pi.div_apply, Pi.one_apply, zero_mul,
    zero_sub, one_mul, hvel]
  simp only [show varianceFlow v t = w from rfl]
  have halg :
      -(n / 2 * (2 * Real.pi * (2 - 4 * w) / (2 * Real.pi * w))) -
          -(2 * (2 - 4 * w)) / (2 * w) ^ 2 * ‖x‖ ^ 2 =
        -2 * radialRate w * n + (4 * radialRate w ^ 2 + 4 * radialRate w) * ‖x‖ ^ 2 := by
    unfold radialRate
    field_simp [hw.ne']
    ring
  rw [halg]
  have hratio :
      Real.exp (Real.log (GaussianBall.normalization n R) -
          (n : ℝ) / 2 * Real.log (2 * Real.pi * w) -
            (1 / (2 * w) - 1) * ‖x‖ ^ 2) = densityRatio n R w x := by
    rfl
  rw [hratio]
  ring

theorem densityRatio_time_deriv (n : ℕ) (R : ℝ) {v t : ℝ}
    (hv : v ∈ Icc (1 / 2) 1) (ht : 0 ≤ t) (x : Space n) :
    deriv (fun τ => densityRatio n R (varianceFlow v τ) x) t =
      (-2 * radialRate (varianceFlow v t) * n +
          (4 * radialRate (varianceFlow v t) ^ 2 +
            4 * radialRate (varianceFlow v t)) * ‖x‖ ^ 2) *
        densityRatio n R (varianceFlow v t) x :=
  (densityRatio_time_hasDerivAt n R hv ht x).deriv

theorem densityRatio_heatEquation (n : ℕ) (R : ℝ) {v t : ℝ}
    (hv : v ∈ Icc (1 / 2) 1) (ht : 0 ≤ t) (x : Space n) :
    deriv (fun τ => densityRatio n R (varianceFlow v τ) x) t =
      (Δ (densityRatio n R (varianceFlow v t))) x -
        inner ℝ ((2 : ℝ) • x) (gradient (densityRatio n R (varianceFlow v t)) x) := by
  rw [densityRatio_time_deriv n R hv ht x,
    densityRatio_laplacian, densityRatio_gradient, real_inner_smul_left,
    real_inner_smul_right, real_inner_self_eq_norm_sq]
  ring

theorem radialRate_nonpos {v : ℝ} (hv : 1 / 2 ≤ v) : radialRate v ≤ 0 := by
  have hvpos : 0 < 2 * v := by linarith
  unfold radialRate
  rw [sub_nonpos]
  exact (div_le_one hvpos).mpr (by linarith)

theorem densityRatio_boundary_normal_nonneg {n : ℕ} {R v : ℝ}
    (hR : 0 < R) (hv : 1 / 2 ≤ v) {x : Space n}
    (hx : ClassicalPDE.radiusSquare 0 x = R ^ 2) :
    0 ≤ inner ℝ (gradient (densityRatio n R v) x)
      (NormalCoordinates.unitNormal (gradient (ClassicalPDE.radiusSquare 0) x)) := by
  have hg := GaussianBall.quadratic_boundary_gradient_ne_zero hR hx
  rw [ClassicalPDE.radiusSquare_gradient, sub_zero]
  have hinner : 0 ≤ inner ℝ x
      (NormalCoordinates.unitNormal ((2 : ℝ) • x)) := by
    have hi := NormalCoordinates.inner_unitNormal hg
    rw [ClassicalPDE.radiusSquare_gradient, sub_zero, real_inner_smul_left] at hi
    nlinarith [norm_nonneg ((2 : ℝ) • x)]
  rw [densityRatio_gradient, real_inner_smul_left]
  exact mul_nonneg (mul_nonneg (by nlinarith [radialRate_nonpos hv])
    (densityRatio_pos n R v x).le) hinner

/-- The density ratio as a continuous function on the closed OU ball. -/
def closureDensityRatio (n : ℕ) (R v : ℝ) : C(closure (GaussianBall.ouDomain n), ℝ) :=
  ⟨fun x => densityRatio n R v x,
    (densityRatio_contDiff n R v).continuous.comp continuous_subtype_val⟩

@[simp] theorem closureDensityRatio_apply (n : ℕ) (R v : ℝ)
    (x : closure (GaussianBall.ouDomain n)) :
    closureDensityRatio n R v x = densityRatio n R v x := rfl

theorem closureDensityRatio_flow_continuous (n : ℕ) (R : ℝ) {v : ℝ}
    (hv : v ∈ Icc (1 / 2) 1) :
    Continuous (fun t : ℝ≥0 => closureDensityRatio n R (varianceFlow v t)) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  apply continuous_iff_continuousAt.mpr
  intro p
  have hvp : 0 < varianceFlow v (p.1 : ℝ) := varianceFlow_pos hv p.1.2
  change ContinuousAt (fun z : ℝ≥0 × closure (GaussianBall.ouDomain n) =>
    densityRatio n R (varianceFlow v (z.1 : ℝ)) (z.2 : Space n)) p
  have hflow : ContinuousAt
      (fun z : ℝ≥0 × closure (GaussianBall.ouDomain n) => varianceFlow v (z.1 : ℝ)) p := by
    unfold varianceFlow
    fun_prop
  have harg : ContinuousAt
      (fun z : ℝ≥0 × closure (GaussianBall.ouDomain n) =>
        2 * Real.pi * varianceFlow v (z.1 : ℝ)) p := continuousAt_const.mul hflow
  have harg0 : 2 * Real.pi * varianceFlow v (p.1 : ℝ) ≠ 0 :=
    mul_ne_zero (by positivity) hvp.ne'
  have hden : ContinuousAt
      (fun z : ℝ≥0 × closure (GaussianBall.ouDomain n) => 2 * varianceFlow v (z.1 : ℝ)) p :=
    continuousAt_const.mul hflow
  have hden0 : 2 * varianceFlow v (p.1 : ℝ) ≠ 0 := mul_ne_zero (by norm_num) hvp.ne'
  have hnorm : ContinuousAt
      (fun z : ℝ≥0 × closure (GaussianBall.ouDomain n) => ‖(z.2 : Space n)‖ ^ 2) p := by
    fun_prop
  have hcA : ContinuousAt (fun _ : ℝ≥0 × closure (GaussianBall.ouDomain n) =>
      Real.log (GaussianBall.normalization n R)) p := continuousAt_const
  have hcn : ContinuousAt (fun _ : ℝ≥0 × closure (GaussianBall.ouDomain n) =>
      (n : ℝ) / 2) p := continuousAt_const
  have hc1 : ContinuousAt (fun _ : ℝ≥0 × closure (GaussianBall.ouDomain n) => (1 : ℝ)) p :=
    continuousAt_const
  unfold densityRatio Barrel.radialExponential logAmplitude radialRate
  exact ((hcA.sub (hcn.mul (harg.log harg0))).sub
    (((hc1.div hden hden0).sub hc1).mul hnorm)).rexp

theorem densityRatio_flow_contDiffAt (n : ℕ) (R : ℝ) {v t : ℝ}
    (hv : v ∈ Icc (1 / 2) 1) (ht : 0 ≤ t) (x : Space n) :
    ContDiffAt ℝ ∞ (fun p : ℝ × Space n => densityRatio n R (varianceFlow v p.1) p.2)
      (t, x) := by
  have hvt : 0 < varianceFlow v t := varianceFlow_pos hv ht
  have hflow : ContDiffAt ℝ ∞ (fun p : ℝ × Space n => varianceFlow v p.1) (t, x) := by
    unfold varianceFlow
    fun_prop
  have harg := (contDiffAt_const (x := (t, x)) (c := 2 * Real.pi)).mul hflow
  have harg0 : 2 * Real.pi * varianceFlow v t ≠ 0 := mul_ne_zero (by positivity) hvt.ne'
  have hden := (contDiffAt_const (x := (t, x)) (c := (2 : ℝ))).mul hflow
  have hden0 : 2 * varianceFlow v t ≠ 0 := mul_ne_zero (by norm_num) hvt.ne'
  have hnorm : ContDiffAt ℝ ∞ (fun p : ℝ × Space n => ‖p.2‖ ^ 2) (t, x) := by
    exact (contDiff_norm_sq ℝ).comp contDiff_snd |>.contDiffAt
  have hcA : ContDiffAt ℝ ∞ (fun _ : ℝ × Space n =>
      Real.log (GaussianBall.normalization n R)) (t, x) := contDiffAt_const
  have hcn : ContDiffAt ℝ ∞ (fun _ : ℝ × Space n => (n : ℝ) / 2) (t, x) :=
    contDiffAt_const
  have hc1 : ContDiffAt ℝ ∞ (fun _ : ℝ × Space n => (1 : ℝ)) (t, x) := contDiffAt_const
  unfold densityRatio Barrel.radialExponential logAmplitude radialRate
  exact ((hcA.sub (hcn.mul (harg.log harg0))).sub
    (((hc1.div hden hden0).sub hc1).mul hnorm)).exp

theorem actual_neumann_finite_realization_of_domain_eq
    {k : ℕ} {D : Set (Space (k + 1))} {q U : Space (k + 1) → ℝ} {c : ℝ}
    (hD : {y | q y < c} = D) (hq : ContDiff ℝ ∞ q) (hqc : ConvexOn ℝ univ q)
    (ho : IsOpen D) (hb : Bornology.IsBounded D) (hc : Convex ℝ D) (hn : D.Nonempty)
    (hr : ∀ x, q x = c → gradient q x ≠ 0) (hU : ContDiff ℝ ∞ U)
    (W : WeightedSobolev.Weight D)
    (hdensity : (fun x => (W.density x : ℝ)) =ᵐ[volume.restrict D]
      (fun x => Real.exp (-U x))) (f : WeightedSobolev.ScalarL2 W) :
    ClassicalPDE.FiniteHeatRealization W (by omega) ho hb hc hn q c U f := by
  subst D
  exact WeightedSobolev.actual_neumann_finite_realization hq hqc hb hn hr hU W hdensity f

/-- The actual continuous reflecting OU heat sends the density ratio at variance `v`
below the density ratio at the evolved variance. -/
theorem continuous_densityRatio_heat_le (k : ℕ) (L : ℝ≥0)
    (hL : LipschitzOnWith L
      (GaussianBall.potential (k + 1) (GaussianBall.radius (k + 1)))
      (GaussianBall.ouDomain (k + 1)))
    {v : ℝ} (hv : v ∈ Icc (1 / 2) 1) (s : ℝ≥0) :
    let n := k + 1
    let hn : 0 < n := by omega
    let D := GaussianBall.ouDomain n
    let W := GaussianBall.ouWeight hn
    let U := GaussianBall.potential n (GaussianBall.radius n)
    letI : CompactSpace (closure D) :=
      isCompact_iff_compactSpace.mp (GaussianBall.ouDomain_bounded n).isCompact_closure
    letI : IsFiniteMeasure (volume.restrict D) :=
      ⟨by simpa using (GaussianBall.ouDomain_bounded n).measure_lt_top (μ := volume)⟩
    ∀ x : closure D,
      WeightedSobolev.continuousNeumannHeat W hn (GaussianBall.ouDomain_open n)
          (GaussianBall.ouDomain_bounded n) (GaussianBall.ouDomain_convex n)
          (GaussianBall.ouDomain_nonempty hn) hL
          (GaussianBall.potential_convex n (GaussianBall.radius n) D
            (GaussianBall.ouDomain_convex n))
          (Filter.Eventually.of_forall fun y =>
            GaussianBall.potential_density n hn (GaussianBall.radius_pos hn) y)
          s (closureDensityRatio n (GaussianBall.radius n) v) x ≤
        closureDensityRatio n (GaussianBall.radius n) (varianceFlow v s) x := by
  let n : ℕ := k + 1
  have hn : 0 < n := by simp [n]
  let R : ℝ := GaussianBall.radius n
  have hR : 0 < R := by simpa only [R] using GaussianBall.radius_pos hn
  let D : Set (Space n) := GaussianBall.ouDomain n
  let W : WeightedSobolev.Weight D := GaussianBall.ouWeight hn
  let U : Space n → ℝ := GaussianBall.potential n R
  have ho : IsOpen D := GaussianBall.ouDomain_open n
  have hbD : Bornology.IsBounded D := GaussianBall.ouDomain_bounded n
  have hcD : Convex ℝ D := GaussianBall.ouDomain_convex n
  have hne : D.Nonempty := GaussianBall.ouDomain_nonempty hn
  have hU : ContDiff ℝ ∞ U := GaussianBall.potential_smooth n R
  have hUc : ConvexOn ℝ D U := GaussianBall.potential_convex n R D hcD
  have hdensity : ∀ᵐ y ∂volume.restrict D, (W.density y : ℝ) = Real.exp (-U y) := by
    apply Filter.Eventually.of_forall
    intro y
    exact GaussianBall.potential_density n hn hR y
  letI : CompactSpace (closure D) :=
    isCompact_iff_compactSpace.mp hbD.isCompact_closure
  letI : IsFiniteMeasure (volume.restrict D) :=
    ⟨by simpa using hbD.measure_lt_top (μ := volume)⟩
  let T := WeightedSobolev.continuousNeumannHeat W hn ho hbD hcD hne hL hUc hdensity
  let g : C(closure D, ℝ) := closureDensityRatio n R v
  dsimp only
  intro x
  change T s g x ≤ closureDensityRatio n R (varianceFlow v s) x
  by_cases hs0 : s = 0
  · subst s
    dsimp only [T]
    rw [WeightedSobolev.continuousNeumannHeat_zero]
    change g x ≤ closureDensityRatio n R (varianceFlow v (0 : ℝ)) x
    simp only [varianceFlow_zero]
    change closureDensityRatio n R v x ≤ closureDensityRatio n R v x
    exact le_rfl
  have hs : 0 < s := lt_of_le_of_ne bot_le (Ne.symm hs0)
  let q : Space n → ℝ := ClassicalPDE.radiusSquare 0
  have hq : ContDiff ℝ ∞ q := ClassicalPDE.radiusSquare_smooth 0
  have hqc : ConvexOn ℝ univ q := GaussianBall.quadratic_convex n
  have hDq : {y : Space n | q y < R ^ 2} = D := by
    simpa only [q, D, R, GaussianBall.ouDomain] using
      GaussianBall.quadratic_sublevel_eq_ball hR
  have hzero : (0 : Space n) ∈ {y | q y < R ^ 2} := by
    rw [hDq]
    simpa [D, GaussianBall.ouDomain] using hR
  have hclq : closure {y : Space n | q y < R ^ 2} = {y | q y ≤ R ^ 2} :=
    ConvexExhaustion.sublevel_closure_of_point hq.continuous hqc hzero
  have hcl : closure D = {y : Space n | q y ≤ R ^ 2} := by
    rw [← hDq]
    exact hclq
  have hfr : frontier D = {y : Space n | q y = R ^ 2} := by
    rw [← hDq]
    exact ConvexExhaustion.sublevel_frontier_of_point hq.continuous hqc hzero
  have hgq : ∀ y, q y = R ^ 2 → gradient q y ≠ 0 := by
    intro y hy
    exact GaussianBall.quadratic_boundary_gradient_ne_zero hR hy
  obtain ⟨K, hK⟩ := ClassicalPDE.compact_gradient_bound hbD.isCompact_closure
    ⟨0, subset_closure (by rwa [← hDq])⟩ isOpen_univ hU.contDiffOn (subset_univ _)
  have hKb : ∀ y ∈ closure D, ‖gradient U y‖ ≤ K := hK
  have hreal := actual_neumann_finite_realization_of_domain_eq hDq hq hqc ho hbD hcD hne
    hgq hU W hdensity (WeightedSobolev.closureInput W ho hbD g)
  let a : ℕ → ℝ≥0 := fun m =>
    ⟨(s : ℝ) / ((m + 2 : ℕ) : ℝ), by positivity⟩
  have ha_pos (m : ℕ) : 0 < a m := by
    change 0 < (s : ℝ) / ((m + 2 : ℕ) : ℝ)
    positivity
  have ha_lt (m : ℕ) : a m < s := by
    change (s : ℝ) / ((m + 2 : ℕ) : ℝ) < (s : ℝ)
    apply div_lt_self (by positivity)
    exact_mod_cast (show 1 < m + 2 by omega)
  have ha_tendsto : Tendsto a atTop (𝓝 0) := by
    rw [← NNReal.tendsto_coe]
    have hden : Tendsto (fun m : ℕ => (((m + 2 : ℕ) : ℝ))) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 2)
    have hinv := tendsto_inv_atTop_zero.comp hden
    have hmul := hinv.const_mul (s : ℝ)
    change Tendsto (fun m : ℕ => (s : ℝ) / (((m + 2 : ℕ) : ℝ))) atTop (𝓝 (0 : ℝ))
    simpa only [div_eq_mul_inv, Function.comp_apply, mul_zero] using hmul
  have hTlim : Tendsto (fun m => T (a m) g) atTop (𝓝 g) :=
    (WeightedSobolev.continuousNeumannHeat_tendsto_zero W hn ho hbD hcD hne
      hL hUc hdensity g).comp ha_tendsto
  have hRlim : Tendsto
      (fun m => closureDensityRatio n R (varianceFlow v (a m))) atTop (𝓝 g) := by
    have hh := (closureDensityRatio_flow_continuous n R hv).continuousAt.tendsto.comp ha_tendsto
    convert hh using 1 <;> simp [Function.comp_def, g]
  have hBlim : Tendsto
      (fun m => ‖T (a m) g - closureDensityRatio n R (varianceFlow v (a m))‖)
      atTop (𝓝 0) := by
    simpa only [sub_self, norm_zero] using (hTlim.sub hRlim).norm
  rw [← sub_nonpos]
  apply ge_of_tendsto' hBlim
  intro m
  let ar : ℝ := a m
  have har0 : 0 < ar := by
    change 0 < (a m : ℝ)
    exact_mod_cast ha_pos m
  have hars : ar < (s : ℝ) := by
    change (a m : ℝ) < (s : ℝ)
    exact_mod_cast ha_lt m
  obtain ⟨J, F, hJ, hJpos, hIJ, hF⟩ := hreal ar s har0 hars
  let H : ℝ → Space n → ℝ := fun τ y =>
    F (τ, y) - densityRatio n R (varianceFlow v τ) y
  let Ht : ℝ → Space n → ℝ := fun τ y =>
    ClassicalPDE.directional ClassicalPDE.timeDirection F (τ, y) -
      ((-2 * radialRate (varianceFlow v τ) * n +
          (4 * radialRate (varianceFlow v τ) ^ 2 + 4 * radialRate (varianceFlow v τ)) * ‖y‖ ^ 2) *
        densityRatio n R (varianceFlow v τ) y)
  have hFeq (τ : ℝ) (hτ : τ ∈ Icc ar (s : ℝ)) (y : Space n) (hy : y ∈ closure D) :
      F (τ, y) = T ⟨τ, har0.le.trans hτ.1⟩ g ⟨y, hy⟩ := by
    let τn : ℝ≥0 := ⟨τ, har0.le.trans hτ.1⟩
    have hτJ : τ ∈ J := hIJ hτ
    have hrep := hF.represents τn hτJ
    have hinput := WeightedSobolev.continuousNeumannHeat_input W hn ho hbD hcD hne
      hL hUc hdensity τn g
    have hclosure := WeightedSobolev.closureInputValue_ae W ho hbD (T τn g)
    change WeightedSobolev.closureInput W ho hbD (T τn g) =ᵐ[W.measure]
      WeightedSobolev.closureExtend (T τn g) at hclosure
    change WeightedSobolev.closureInput W ho hbD (T τn g) =
      WeightedSobolev.neumannHeat W hn ho hbD hcD hne τn
        (WeightedSobolev.closureInput W ho hbD g) at hinput
    rw [hinput] at hclosure
    have haeW : ClassicalPDE.spatialSlice F τ =ᵐ[W.measure]
        WeightedSobolev.closureExtend (T τn g) := hrep.symm.trans hclosure
    have heq := DomainBasics.continuous_representatives_agree ho
      (hF.continuous_slice hcl hτJ) (WeightedSobolev.closureExtend_continuousOn _)
      (W.ae_iff.mp haeW)
    have he := heq hy
    rw [WeightedSobolev.closureExtend_apply _ hy] at he
    exact he
  have hreg : ClassicalPDE.CylinderRegularity H Ht ar s
      (closure {y : Space n | q y < R ^ 2}) := by
    refine ⟨?_, ?_, ?_⟩
    · intro p hp
      have hpJ : p.1 ∈ J := hIJ hp.1
      have hp0 : 0 ≤ p.1 := har0.le.trans hp.1.1
      have hpq : q p.2 ≤ R ^ 2 := by
        have hh := hp.2
        rw [hclq] at hh
        exact hh
      have hFc := (hF.regular p.1 hpJ p.2 hpq).continuousAt
      have hrc := (densityRatio_flow_contDiffAt n R hv hp0 p.2).continuousAt
      exact hFc.sub hrc |>.continuousWithinAt
    · intro τ hτ y hy
      have hτJ : τ ∈ J := hIJ hτ
      have hyq : q y ≤ R ^ 2 := by
        have hh := hy
        rw [hclq] at hh
        exact hh
      change ContDiffAt ℝ 2 (fun z => F (τ, z) - densityRatio n R (varianceFlow v τ) z) y
      have hF4 := hF.regular τ hτJ y hyq
      have hF2 : ContDiffAt ℝ 2 F (τ, y) := hF4.of_le (by norm_num)
      have hFs : ContDiffAt ℝ 2 (ClassicalPDE.spatialSlice F τ) y :=
        ClassicalPDE.spatialSlice_contDiffAt hF2
      have hrs : ContDiffAt ℝ 2 (densityRatio n R (varianceFlow v τ)) y :=
        (densityRatio_contDiff n R (varianceFlow v τ)).contDiffAt.of_le (by decide)
      exact hFs.sub hrs
    · intro τ hτ y hy
      have hτJ : τ ∈ J := hIJ hτ
      have hτ0 : 0 ≤ τ := har0.le.trans hτ.1
      have hyq : q y ≤ R ^ 2 := by
        have hh := hy
        rw [hclq] at hh
        exact hh
      have hF1 : ContDiffAt ℝ 1 F (τ, y) :=
        (hF.regular τ hτJ y hyq).of_le (by norm_num)
      have hFt := ClassicalPDE.time_hasDerivAt
        (hF1.differentiableAt (by norm_num))
      exact (hFt.sub (densityRatio_time_hasDerivAt n R hv hτ0 y)).hasDerivWithinAt
  have hKb' : ∀ y ∈ closure {z : Space n | q z < R ^ 2}, ‖gradient U y‖ ≤ K := by
    intro y hy
    apply hKb y
    rw [← hDq]
    exact hy
  have hcomp := ClassicalPDE.convex_parabolic_comparison
    (q := q) (c := R ^ 2) (s := ar) (T := (s : ℝ))
    (B := ‖T (a m) g - closureDensityRatio n R (varianceFlow v (a m))‖)
    (K := K) (H := H) (Ht := Ht) (b := gradient U)
    hq hqc (by simpa only [hDq] using hbD) (by simpa only [hDq] using hne)
    (by
      intro y hy
      apply hgq y
      have hyD : y ∈ frontier D := by rwa [hDq] at hy
      rw [hfr] at hyD
      exact hyD) hKb' hreg
    (by
      intro τ hτ y hy
      have hτJ : τ ∈ J := hIJ ⟨hτ.1.le, hτ.2⟩
      have hτ0 : 0 ≤ τ := har0.le.trans hτ.1.le
      have hF4 := hF.regular τ hτJ y hy.le
      have hF2 : ContDiffAt ℝ 2 F (τ, y) := hF4.of_le (by norm_num)
      have hFs : ContDiffAt ℝ 2 (ClassicalPDE.spatialSlice F τ) y :=
        ClassicalPDE.spatialSlice_contDiffAt hF2
      have hrs : ContDiffAt ℝ 2 (densityRatio n R (varianceFlow v τ)) y :=
        (densityRatio_contDiff n R (varianceFlow v τ)).contDiffAt.of_le (by decide)
      have hlap : (Δ (H τ)) y = (Δ (ClassicalPDE.spatialSlice F τ)) y -
          (Δ (densityRatio n R (varianceFlow v τ))) y := by
        change (Δ (ClassicalPDE.spatialSlice F τ -
          densityRatio n R (varianceFlow v τ))) y = _
        exact hFs.laplacian_sub hrs
      have hgrad : gradient (H τ) y = gradient (ClassicalPDE.spatialSlice F τ) y -
          gradient (densityRatio n R (varianceFlow v τ)) y := by
        change gradient (ClassicalPDE.spatialSlice F τ -
          densityRatio n R (varianceFlow v τ)) y = _
        exact ClassicalPDE.gradient_sub_at (d := n)
          (hFs.differentiableAt (by norm_num)) (hrs.differentiableAt (by norm_num))
      have hratio :
          ((-2 * radialRate (varianceFlow v τ) * n +
              (4 * radialRate (varianceFlow v τ) ^ 2 +
                4 * radialRate (varianceFlow v τ)) * ‖y‖ ^ 2) *
            densityRatio n R (varianceFlow v τ) y) =
            (Δ (densityRatio n R (varianceFlow v τ))) y -
              inner ℝ ((2 : ℝ) • y)
                (gradient (densityRatio n R (varianceFlow v τ)) y) := by
        calc
          _ = deriv (fun u => densityRatio n R (varianceFlow v u) y) τ :=
            (densityRatio_time_deriv n R hv hτ0 y).symm
          _ = _ := densityRatio_heatEquation n R hv hτ0 y
      change Ht τ y - (Δ (H τ)) y + inner ℝ (gradient U y) (gradient (H τ) y) ≤ 0
      dsimp only [Ht]
      rw [hlap, hgrad,
        hF.heat τ hτJ y hy,
        GaussianBall.potential_gradient n R y,
        inner_sub_right, hratio]
      ring_nf
      exact le_rfl)
    (by
      intro τ hτ y hy
      have hτJ : τ ∈ J := hIJ hτ
      have hyq : q y ≤ R ^ 2 := by
        have hh := hy.1
        rw [hclq] at hh
        exact hh
      have hF4 := hF.regular τ hτJ y hyq
      have hF2 : ContDiffAt ℝ 2 F (τ, y) := hF4.of_le (by norm_num)
      have hFs : ContDiffAt ℝ 2 (ClassicalPDE.spatialSlice F τ) y :=
        ClassicalPDE.spatialSlice_contDiffAt hF2
      have hrs : ContDiffAt ℝ 2 (densityRatio n R (varianceFlow v τ)) y :=
        (densityRatio_contDiff n R (varianceFlow v τ)).contDiffAt.of_le (by decide)
      have hyDfr : y ∈ frontier D := by rwa [hDq] at hy
      have hylevel : q y = R ^ 2 := by
        rw [hfr] at hyDfr
        exact hyDfr
      have hgrad : gradient (H τ) y = gradient (ClassicalPDE.spatialSlice F τ) y -
          gradient (densityRatio n R (varianceFlow v τ)) y := by
        change gradient (ClassicalPDE.spatialSlice F τ -
          densityRatio n R (varianceFlow v τ)) y = _
        exact ClassicalPDE.gradient_sub_at (d := n)
          (hFs.differentiableAt (by norm_num)) (hrs.differentiableAt (by norm_num))
      change inner ℝ (gradient (H τ) y) (NormalCoordinates.unitNormal (gradient q y)) ≤ 0
      rw [hgrad, inner_sub_left, hF.neumann τ hτJ y hylevel, zero_sub]
      have hvflow : 1 / 2 ≤ varianceFlow v τ :=
        (varianceFlow_mem_Icc hv (har0.le.trans hτ.1)).1
      exact neg_nonpos.mpr (densityRatio_boundary_normal_nonneg hR
        hvflow hylevel))
    (by
      intro y hy
      have hyD : y ∈ closure D := by
        rw [← hDq]
        exact hy
      have hya : F (ar, y) = T (a m) g ⟨y, hyD⟩ := by
        have ham : (⟨ar, har0.le.trans le_rfl⟩ : ℝ≥0) = a m := by
          ext
          rfl
        simpa only [ham] using hFeq ar ⟨le_rfl, hars.le⟩ y hyD
      change F (ar, y) - densityRatio n R (varianceFlow v ar) y ≤ _
      rw [hya]
      have hbnd := (T (a m) g - closureDensityRatio n R (varianceFlow v (a m))).norm_coe_le_norm
        ⟨y, hyD⟩
      simpa only [ContinuousMap.sub_apply, closureDensityRatio_apply, Real.norm_eq_abs, ar]
        using (le_abs_self (T (a m) g ⟨y, hyD⟩ -
          closureDensityRatio n R (varianceFlow v (a m)) ⟨y, hyD⟩)).trans hbnd)
  have hxcl : (x : Space n) ∈ closure {y : Space n | q y < R ^ 2} := by
    rw [hDq]
    exact x.property
  have hh := hcomp (s : ℝ) ⟨hars.le, le_rfl⟩ (x : Space n) hxcl
  change F (s, x) - densityRatio n R (varianceFlow v s) x ≤ _ at hh
  have hFsx : F (s, x) = T s g x := by
    have hsnn : (⟨(s : ℝ), har0.le.trans hars.le⟩ : ℝ≥0) = s := by
      ext
      rfl
    simpa only [hsnn] using hFeq s ⟨hars.le, le_rfl⟩ x x.property
  simpa only [hFsx, closureDensityRatio_apply] using hh

theorem productGaussian_density_formula (n : ℕ) {v : ℝ≥0} (hv : 0 < v)
    (y : Space n) :
    ProductGaussian.density n v y =
      (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ ^ n *
        Real.exp (-‖y‖ ^ 2 / (2 * (v : ℝ))) := by
  unfold ProductGaussian.density ProductGaussian.piDensity gaussianPDFReal
  simp only [sub_zero]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ← Real.exp_sum, EuclideanSpace.real_norm_sq_eq]
  congr 1
  rw [← Finset.sum_div, Finset.sum_neg_distrib]

theorem inverse_sqrt_pow_eq_exp (n : ℕ) {z : ℝ} (hz : 0 < z) :
    (Real.sqrt z)⁻¹ ^ n = Real.exp (-(n : ℝ) / 2 * Real.log z) := by
  have hsqrt : Real.sqrt z = Real.exp (Real.log z / 2) := by
    calc
      Real.sqrt z = Real.exp (Real.log (Real.sqrt z)) :=
        (Real.exp_log (Real.sqrt_pos.2 hz)).symm
      _ = Real.exp (Real.log z / 2) := by rw [Real.log_sqrt hz.le]
  rw [hsqrt, ← Real.exp_neg, ← Real.exp_nat_mul]
  congr 1
  ring

theorem densityRatio_mul_normalizedDensity (n : ℕ) (hn : 0 < n) {R : ℝ} (hR : 0 < R)
    {v : ℝ≥0} (hv : 0 < v) (y : Space n) :
    densityRatio n R v y * GaussianBall.normalizedDensity n R y =
      ProductGaussian.density n v y := by
  have hA : 0 < GaussianBall.normalization n R := by
    exact GaussianBall.normalization_pos hn hR
  have hz : 0 < 2 * Real.pi * (v : ℝ) := by positivity
  have hvR : 0 < (v : ℝ) := by exact_mod_cast hv
  have harg :
      (Real.log (GaussianBall.normalization n R) -
          (n : ℝ) / 2 * Real.log (2 * Real.pi * (v : ℝ)) -
        (1 / (2 * (v : ℝ)) - 1) * ‖y‖ ^ 2) + (-‖y‖ ^ 2) =
        Real.log (GaussianBall.normalization n R) +
          (-(n : ℝ) / 2 * Real.log (2 * Real.pi * (v : ℝ)) -
            ‖y‖ ^ 2 / (2 * (v : ℝ))) := by
    field_simp [hvR.ne']
    ring
  rw [productGaussian_density_formula n hv y, inverse_sqrt_pow_eq_exp n hz]
  unfold densityRatio Barrel.radialExponential logAmplitude radialRate
  unfold GaussianBall.normalizedDensity GaussianBall.density
  calc
    Real.exp
          (Real.log (GaussianBall.normalization n R) -
              (n : ℝ) / 2 * Real.log (2 * Real.pi * (v : ℝ)) -
            (1 / (2 * (v : ℝ)) - 1) * ‖y‖ ^ 2) *
        ((GaussianBall.normalization n R)⁻¹ * Real.exp (-‖y‖ ^ 2)) =
        (GaussianBall.normalization n R)⁻¹ *
          (Real.exp
            (Real.log (GaussianBall.normalization n R) -
                (n : ℝ) / 2 * Real.log (2 * Real.pi * (v : ℝ)) -
              (1 / (2 * (v : ℝ)) - 1) * ‖y‖ ^ 2) *
            Real.exp (-‖y‖ ^ 2)) := by ring
    _ = (GaussianBall.normalization n R)⁻¹ *
          Real.exp
            ((Real.log (GaussianBall.normalization n R) -
                (n : ℝ) / 2 * Real.log (2 * Real.pi * (v : ℝ)) -
              (1 / (2 * (v : ℝ)) - 1) * ‖y‖ ^ 2) + (-‖y‖ ^ 2)) := by
        rw [Real.exp_add]
    _ = (GaussianBall.normalization n R)⁻¹ *
          Real.exp (Real.log (GaussianBall.normalization n R) +
            (-(n : ℝ) / 2 * Real.log (2 * Real.pi * (v : ℝ)) -
              ‖y‖ ^ 2 / (2 * (v : ℝ)))) := by rw [harg]
    _ = Real.exp (-(n : ℝ) / 2 * Real.log (2 * Real.pi * (v : ℝ)) -
          ‖y‖ ^ 2 / (2 * (v : ℝ))) := by
        rw [Real.exp_add, Real.exp_log hA]
        field_simp [hA.ne']
    _ = Real.exp (-(n : ℝ) / 2 * Real.log (2 * Real.pi * (v : ℝ))) *
          Real.exp (-‖y‖ ^ 2 / (2 * (v : ℝ))) := by
        rw [← Real.exp_add]
        congr 1
        ring

theorem closureDensityRatio_inner_eq_gaussian_integral {n : ℕ} (hn : 0 < n)
    {v : ℝ≥0} (hv : 0 < v)
    (h : WeightedSobolev.ScalarL2 (GaussianBall.ouWeight hn)) :
    let D := GaussianBall.ouDomain n
    let W := GaussianBall.ouWeight hn
    letI : CompactSpace (closure D) :=
      isCompact_iff_compactSpace.mp (GaussianBall.ouDomain_bounded n).isCompact_closure
    letI : IsFiniteMeasure (volume.restrict D) :=
      ⟨by simpa using (GaussianBall.ouDomain_bounded n).measure_lt_top (μ := volume)⟩
    inner ℝ
        (WeightedSobolev.closureInput W (GaussianBall.ouDomain_open n)
          (GaussianBall.ouDomain_bounded n)
          (closureDensityRatio n (GaussianBall.radius n) v)) h =
      ∫ y in D, ProductGaussian.density n v y * h y := by
  let D : Set (Space n) := GaussianBall.ouDomain n
  let W : WeightedSobolev.Weight D := GaussianBall.ouWeight hn
  have ho : IsOpen D := GaussianBall.ouDomain_open n
  have hb : Bornology.IsBounded D := GaussianBall.ouDomain_bounded n
  have hR : 0 < GaussianBall.radius n := GaussianBall.radius_pos hn
  let g : C(closure D, ℝ) := closureDensityRatio n (GaussianBall.radius n) v
  letI : CompactSpace (closure D) :=
    isCompact_iff_compactSpace.mp hb.isCompact_closure
  letI : IsFiniteMeasure (volume.restrict D) :=
    ⟨by simpa using hb.measure_lt_top (μ := volume)⟩
  have hwd : (fun y => (W.density y : ℝ)) =ᵐ[volume.restrict D]
      GaussianBall.normalizedDensity n (GaussianBall.radius n) := by
    apply Filter.Eventually.of_forall
    intro y
    exact GaussianBall.weight_real_density n hn hR y
  dsimp only
  rw [L2.inner_def, W.integral_real_density hwd]
  apply integral_congr_ae
  filter_upwards [W.ae_iff.mp (WeightedSobolev.closureInput_ae W ho hb g),
    ae_restrict_mem ho.measurableSet] with y hgy hy
  rw [hgy, WeightedSobolev.closureExtend_apply g (subset_closure hy)]
  simp only [g, closureDensityRatio_apply, RCLike.inner_apply, conj_trivial, smul_eq_mul]
  change GaussianBall.normalizedDensity n (GaussianBall.radius n) y *
      (h y * densityRatio n (GaussianBall.radius n) v y) =
    ProductGaussian.density n v y * h y
  rw [mul_comm (h y), ← mul_assoc,
    mul_comm (GaussianBall.normalizedDensity n (GaussianBall.radius n) y),
    densityRatio_mul_normalizedDensity n hn hR hv y]

/-- The density-ratio comparison in the actual weighted L2 space, paired
against an arbitrary nonnegative L2 input. -/
theorem densityRatio_neumannHeat_inner_le (k : ℕ) (L : ℝ≥0)
    (hL : LipschitzOnWith L
      (GaussianBall.potential (k + 1) (GaussianBall.radius (k + 1)))
      (GaussianBall.ouDomain (k + 1)))
    {v : ℝ} (hv : v ∈ Icc (1 / 2) 1) (s : ℝ≥0) :
    let n := k + 1
    let hn : 0 < n := by omega
    let D := GaussianBall.ouDomain n
    let W := GaussianBall.ouWeight hn
    letI : CompactSpace (closure D) :=
      isCompact_iff_compactSpace.mp (GaussianBall.ouDomain_bounded n).isCompact_closure
    letI : IsFiniteMeasure (volume.restrict D) :=
      ⟨by simpa using (GaussianBall.ouDomain_bounded n).measure_lt_top (μ := volume)⟩
    ∀ f : WeightedSobolev.ScalarL2 W,
      (∀ᵐ y ∂W.measure, 0 ≤ f y) →
      inner ℝ
          (WeightedSobolev.closureInput W (GaussianBall.ouDomain_open n)
            (GaussianBall.ouDomain_bounded n)
            (closureDensityRatio n (GaussianBall.radius n) v))
          (WeightedSobolev.neumannHeat W hn (GaussianBall.ouDomain_open n)
            (GaussianBall.ouDomain_bounded n) (GaussianBall.ouDomain_convex n)
            (GaussianBall.ouDomain_nonempty hn) s f) ≤
        inner ℝ
          (WeightedSobolev.closureInput W (GaussianBall.ouDomain_open n)
            (GaussianBall.ouDomain_bounded n)
            (closureDensityRatio n (GaussianBall.radius n) (varianceFlow v s))) f := by
  let n : ℕ := k + 1
  have hn : 0 < n := by simp [n]
  let D : Set (Space n) := GaussianBall.ouDomain n
  let W : WeightedSobolev.Weight D := GaussianBall.ouWeight hn
  have ho : IsOpen D := GaussianBall.ouDomain_open n
  have hb : Bornology.IsBounded D := GaussianBall.ouDomain_bounded n
  have hc : Convex ℝ D := GaussianBall.ouDomain_convex n
  have hne : D.Nonempty := GaussianBall.ouDomain_nonempty hn
  let U : Space n → ℝ := GaussianBall.potential n (GaussianBall.radius n)
  have hUc : ConvexOn ℝ D U := GaussianBall.potential_convex n
    (GaussianBall.radius n) D hc
  have hdensity : ∀ᵐ y ∂volume.restrict D,
      ((W.density y : ℝ) = Real.exp (-U y)) := by
    apply Filter.Eventually.of_forall
    intro y
    exact GaussianBall.potential_density n hn (GaussianBall.radius_pos hn) y
  letI : CompactSpace (closure D) :=
    isCompact_iff_compactSpace.mp hb.isCompact_closure
  letI : IsFiniteMeasure (volume.restrict D) :=
    ⟨by simpa using hb.measure_lt_top (μ := volume)⟩
  let T := WeightedSobolev.continuousNeumannHeat W hn ho hb hc hne hL hUc hdensity
  let gv : C(closure D, ℝ) := closureDensityRatio n (GaussianBall.radius n) v
  let gvs : C(closure D, ℝ) :=
    closureDensityRatio n (GaussianBall.radius n) (varianceFlow v s)
  let iv := WeightedSobolev.closureInput W ho hb gv
  let ivs := WeightedSobolev.closureInput W ho hb gvs
  dsimp only
  intro f hf
  have hpoint : ∀ x : closure D, T s gv x ≤ gvs x := by
    simpa only [n, D, W, hn, T, gv, gvs, ho, hb, hc, hne, U, hUc, hdensity] using
      continuous_densityRatio_heat_le k L hL hv s
  have hae : ∀ᵐ y ∂W.measure,
      WeightedSobolev.neumannHeat W hn ho hb hc hne s iv y ≤ ivs y := by
    have hh := (WeightedSobolev.closureInput_order_iff W ho hb (T s gv) gvs).mpr hpoint
    rw [WeightedSobolev.continuousNeumannHeat_input W hn ho hb hc hne hL hUc hdensity]
      at hh
    exact hh
  have hdiff : ∀ᵐ y ∂W.measure,
      0 ≤ (ivs - WeightedSobolev.neumannHeat W hn ho hb hc hne s iv) y := by
    filter_upwards [hae,
      Lp.coeFn_sub ivs (WeightedSobolev.neumannHeat W hn ho hb hc hne s iv)] with y hy hsub
    rw [hsub, Pi.sub_apply]
    exact sub_nonneg.mpr hy
  have hnon := OrderL2.inner_nonneg
    (ivs - WeightedSobolev.neumannHeat W hn ho hb hc hne s iv) f hdiff hf
  rw [inner_sub_left] at hnon
  have hsym := WeightedSobolev.neumannHeat_symmetric W hn ho hb hc hne s iv f
  have hlocal : inner ℝ iv (WeightedSobolev.neumannHeat W hn ho hb hc hne s f) ≤
      inner ℝ ivs f := by
    calc
      _ = inner ℝ (WeightedSobolev.neumannHeat W hn ho hb hc hne s iv) f := hsym.symm
      _ ≤ _ := sub_nonneg.mp hnon
  simpa only [n, D, W, iv, ivs, gv, gvs] using hlocal

def varianceFlowNNReal (v t : ℝ≥0) : ℝ≥0 := Real.toNNReal (varianceFlow v t)

theorem coe_varianceFlowNNReal {v t : ℝ≥0} (hv : v ∈ Icc (1 / 2) 1) :
    (varianceFlowNNReal v t : ℝ) = varianceFlow v t := by
  apply Real.coe_toNNReal
  exact (varianceFlow_pos (by exact_mod_cast hv) t.coe_nonneg).le

/-- Gaussian pairing for the actual reflecting OU heat. Both integrals use
the unnormalized Gaussian density restricted to the open ball. -/
theorem gaussian_neumannHeat_pairing (k : ℕ) (L : ℝ≥0)
    (hL : LipschitzOnWith L
      (GaussianBall.potential (k + 1) (GaussianBall.radius (k + 1)))
      (GaussianBall.ouDomain (k + 1)))
    {v : ℝ≥0} (hv : v ∈ Icc (1 / 2) 1) (s : ℝ≥0)
    (f : WeightedSobolev.ScalarL2 (GaussianBall.ouWeight (n := k + 1) (by omega)))
    (hf : ∀ᵐ y ∂(GaussianBall.ouWeight (n := k + 1) (by omega)).measure,
      0 ≤ f y) :
    (∫ y in GaussianBall.ouDomain (k + 1),
        ProductGaussian.density (k + 1) v y *
          WeightedSobolev.neumannHeat (GaussianBall.ouWeight (n := k + 1) (by omega))
            (by omega) (GaussianBall.ouDomain_open (k + 1))
            (GaussianBall.ouDomain_bounded (k + 1))
            (GaussianBall.ouDomain_convex (k + 1))
            (GaussianBall.ouDomain_nonempty (by omega)) s f y) ≤
      ∫ y in GaussianBall.ouDomain (k + 1),
        ProductGaussian.density (k + 1) (varianceFlowNNReal v s) y * f y := by
  let n : ℕ := k + 1
  have hn : 0 < n := by simp [n]
  have hvR : (v : ℝ) ∈ Icc (1 / 2) 1 := by exact_mod_cast hv
  have hvpos : 0 < v := lt_of_lt_of_le (by norm_num) hv.1
  have hflowpos : 0 < varianceFlowNNReal v s := by
    apply NNReal.coe_pos.mp
    rw [coe_varianceFlowNNReal hv]
    exact varianceFlow_pos hvR s.coe_nonneg
  have hi := densityRatio_neumannHeat_inner_le k L hL hvR s f hf
  rw [closureDensityRatio_inner_eq_gaussian_integral hn hvpos] at hi
  rw [← coe_varianceFlowNNReal hv] at hi
  rw [closureDensityRatio_inner_eq_gaussian_integral hn hflowpos] at hi
  simpa only [n] using hi

/-- A single deviation size that works uniformly for every Gaussian variance
in `[1/2,1]`. -/
def uniformDeviation (β d : ℝ) : ℝ := min (1 / 4) (min (β / 2) (d / 4))

theorem uniformDeviation_pos {β d : ℝ} (hβ : 0 < β) (hd : 0 < d) :
    0 < uniformDeviation β d := by
  unfold uniformDeviation
  positivity

theorem uniformDeviation_bounds (β d : ℝ) :
    uniformDeviation β d ≤ 1 / 4 ∧
      uniformDeviation β d ≤ β / 2 ∧ uniformDeviation β d ≤ d / 4 := by
  exact ⟨min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
    (min_le_right _ _).trans (min_le_right _ _)⟩

/-- Outside the three deviations centered at the actual variance and actual
Gaussian means, the core parameter is exactly on its hot plateau. -/
theorem exceptional_subset_uniform {n : ℕ} (ψ : ℝ → ℝ) {β d mψ mExcess : ℝ}
    (b : ℝ) {v : ℝ≥0} (hv : v ∈ Icc (1 / 2) 1)
    (hβ : 0 < β) (hd : 0 < d) (hψmean : mψ ≤ -β)
    (hexcess : d ≤ mExcess) :
    CoreMass.exceptional (n := n) ψ β d b ⊆
      (CoreMass.deviationEvent (fun r : ℝ => r ^ 2) v (uniformDeviation β d) ∪
        CoreMass.deviationEvent ψ mψ (uniformDeviation β d)) ∪
        CoreMass.deviationEvent Clipping.excess mExcess (uniformDeviation β d) := by
  intro y hy
  by_contra h
  have hq : |Empirical.average (fun r : ℝ => r ^ 2) y - (v : ℝ)| <
      uniformDeviation β d := by
    by_contra hn
    exact h (Or.inl (Or.inl (le_of_not_gt hn)))
  have hf : |Empirical.average ψ y - mψ| < uniformDeviation β d := by
    by_contra hn
    exact h (Or.inl (Or.inr (le_of_not_gt hn)))
  have hh : |Empirical.average Clipping.excess y - mExcess| <
      uniformDeviation β d := by
    by_contra hn
    exact h (Or.inr (le_of_not_gt hn))
  have hbds := uniformDeviation_bounds β d
  have hvR : (v : ℝ) ≤ 1 := by exact_mod_cast hv.2
  have hz : CoreCutoff.theta β d (CoreStatistics.statistics ψ y) = 0 := by
    apply CoreCutoff.zero hβ hd
    · change Empirical.average (fun r : ℝ => r ^ 2) y ≤ 5 / 4
      linarith [(abs_lt.mp hq).2, hbds.1]
    · change Empirical.average ψ y ≤ -β / 2
      linarith [(abs_lt.mp hf).2, hbds.2.1]
    · change 3 * d / 4 ≤ Empirical.average Clipping.excess y
      linarith [(abs_lt.mp hh).1, hbds.2.2]
  exact hy (by simp only [CoreMass.exceptional, CoreParameter.parameter, hz,
    mul_zero, add_zero])

/-- Uniform product-Gaussian concentration for the actual exceptional set,
valid at every variance in `[1/2,1]`. -/
theorem productGaussian_exceptional_probability {n : ℕ} (hn : 0 < n)
    {ψ : ℝ → ℝ} (hψ : Measurable ψ) {M : ℝ} (hM : ∀ r, |ψ r| ≤ M)
    {v : ℝ≥0} (hv : v ∈ Icc (1 / 2) 1) {β d : ℝ}
    (hβ : 0 < β) (hd : 0 < d)
    (hψmean : (∫ r, ψ r ∂gaussianReal 0 v) ≤ -β)
    (hexcess : d ≤ ∫ r, Clipping.excess r ∂gaussianReal 0 v) (b : ℝ) :
    (ProductGaussian.probability n v).real (CoreMass.exceptional ψ β d b) ≤
      6 * Real.exp (-GaussianStatistics.concentrationRate M
        (uniformDeviation β d) * n) := by
  let μ : Measure (Space n) := ProductGaussian.probability n v
  let mψ : ℝ := ∫ r, ψ r ∂gaussianReal 0 v
  let mExcess : ℝ := ∫ r, Clipping.excess r ∂gaussianReal 0 v
  have hε := uniformDeviation_pos hβ hd
  have hdev (j : Fin 3) := GaussianStatistics.empirical_statistic_deviation hψ hM hn
    (μ := μ) (v := fun _ => v) (fun _ => hv.1) (fun _ => hv.2)
    (X := fun i (y : Space n) => y i) (fun i => ProductGaussian.coordinate_measurable n i)
    (ProductGaussian.independent n v) (ProductGaussian.coordinate_law n v) hε j
  have h₀ := hdev 0
  have h₁ := hdev 1
  have h₂ := hdev 2
  have hsq : (∫ x : ℝ, x ^ 2 ∂gaussianReal 0 v) = (v : ℝ) := by
    simpa using CoreMass.gaussian_square_mean v
  change μ.real {y : Space n | uniformDeviation β d ≤
    |(n : ℝ)⁻¹ * ∑ i : Fin n,
      (GaussianStatistics.statistic ψ 0 (y i) -
        ∫ x : ℝ, GaussianStatistics.statistic ψ 0 x ∂gaussianReal 0 v)|} ≤ _ at h₀
  simp_rw [CoreMass.centered_average hn] at h₀
  change μ.real (CoreMass.deviationEvent (fun x : ℝ => x ^ 2)
    (∫ x : ℝ, x ^ 2 ∂gaussianReal 0 v) (uniformDeviation β d)) ≤ _ at h₀
  rw [hsq] at h₀
  change μ.real {y : Space n | uniformDeviation β d ≤
    |(n : ℝ)⁻¹ * ∑ i : Fin n,
      (GaussianStatistics.statistic ψ 1 (y i) -
        ∫ x : ℝ, GaussianStatistics.statistic ψ 1 x ∂gaussianReal 0 v)|} ≤ _ at h₁
  simp_rw [CoreMass.centered_average hn] at h₁
  change μ.real (CoreMass.deviationEvent Clipping.excess mExcess
    (uniformDeviation β d)) ≤ _ at h₁
  change μ.real {y : Space n | uniformDeviation β d ≤
    |(n : ℝ)⁻¹ * ∑ i : Fin n,
      (GaussianStatistics.statistic ψ 2 (y i) -
        ∫ x : ℝ, GaussianStatistics.statistic ψ 2 x ∂gaussianReal 0 v)|} ≤ _ at h₂
  simp_rw [CoreMass.centered_average hn] at h₂
  change μ.real (CoreMass.deviationEvent ψ mψ (uniformDeviation β d)) ≤ _ at h₂
  have hsub := measureReal_mono (μ := μ)
    (exceptional_subset_uniform ψ b hv hβ hd hψmean hexcess)
  refine hsub.trans ?_
  have hu := measureReal_union_le (μ := μ)
    (CoreMass.deviationEvent (n := n) (fun r : ℝ => r ^ 2) v
      (uniformDeviation β d) ∪ CoreMass.deviationEvent ψ mψ (uniformDeviation β d))
    (CoreMass.deviationEvent Clipping.excess mExcess (uniformDeviation β d))
  have huv := measureReal_union_le (μ := μ)
    (CoreMass.deviationEvent (n := n) (fun r : ℝ => r ^ 2) v
      (uniformDeviation β d))
    (CoreMass.deviationEvent ψ mψ (uniformDeviation β d))
  dsimp only [μ] at h₀ h₁ h₂ hsub ⊢
  linarith

theorem productGaussian_real_eq_setIntegral {n : ℕ} {v : ℝ≥0} (hv : v ≠ 0)
    {A : Set (Space n)} (hA : MeasurableSet A) :
    (ProductGaussian.probability n v).real A =
      ∫ y in A, ProductGaussian.density n v y := by
  rw [ProductGaussian.probability_eq_density n hv]
  calc
    _ = ∫ y in A, (1 : ℝ) ∂volume.withDensity
        (fun y : Space n => ENNReal.ofReal (ProductGaussian.density n v y)) := by
      rw [integral_const]
      simp only [measureReal_def, Measure.restrict_apply_univ A, smul_eq_mul, mul_one]
    _ = ∫ y in A, ProductGaussian.density n v y := by
      rw [setIntegral_withDensity_eq_setIntegral_toReal_smul
        (ProductGaussian.density_continuous n v).measurable.ennreal_ofReal
        (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) (fun _ => (1 : ℝ)) hA]
      apply integral_congr_ae
      filter_upwards [] with y
      have hd : 0 ≤ ProductGaussian.density n v y :=
        ProductGaussian.piDensity_nonneg n v (WithLp.ofLp y)
      simp [ENNReal.toReal_ofReal hd]

theorem exceptional_measurable {n : ℕ} {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ)
    (β d b : ℝ) : MeasurableSet (CoreMass.exceptional (n := n) ψ β d b) := by
  change MeasurableSet ((CoreParameter.parameter ψ β d b) ⁻¹' ({2} : Set ℝ)ᶜ)
  exact (CoreParameter.contDiff hψ β d b).continuous.measurable
    (MeasurableSet.singleton 2).compl

/-- The exceptional-set indicator as an element of the actual weighted L2
space used by the reflecting OU heat. -/
def exceptionalIndicator (k : ℕ) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ)
    (β d b : ℝ) :
    WeightedSobolev.ScalarL2 (GaussianBall.ouWeight (n := k + 1) (by omega)) := by
  let n := k + 1
  have hn : 0 < n := by simp [n]
  let D : Set (Space n) := GaussianBall.ouDomain n
  let W : WeightedSobolev.Weight D := GaussianBall.ouWeight hn
  let E : Set (Space n) := CoreMass.exceptional ψ β d b
  letI : IsFiniteMeasure (volume.restrict D) :=
    ⟨by simpa using (GaussianBall.ouDomain_bounded n).measure_lt_top (μ := volume)⟩
  exact indicatorConstLp 2 (exceptional_measurable hψ β d b)
    (measure_ne_top W.measure E) (1 : ℝ)

theorem exceptionalIndicator_ae (k : ℕ) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ)
    (β d b : ℝ) :
    let n := k + 1
    let hn : 0 < n := by omega
    let D := GaussianBall.ouDomain n
    let W := GaussianBall.ouWeight hn
    let E : Set (Space n) := CoreMass.exceptional ψ β d b
    ⇑(exceptionalIndicator k hψ β d b) =ᵐ[W.measure]
      E.indicator (fun _ => (1 : ℝ)) := by
  let n := k + 1
  have hn : 0 < n := by simp [n]
  let D : Set (Space n) := GaussianBall.ouDomain n
  let W : WeightedSobolev.Weight D := GaussianBall.ouWeight hn
  let E : Set (Space n) := CoreMass.exceptional ψ β d b
  letI : IsFiniteMeasure (volume.restrict D) :=
    ⟨by simpa using (GaussianBall.ouDomain_bounded n).measure_lt_top (μ := volume)⟩
  dsimp only
  unfold exceptionalIndicator
  exact indicatorConstLp_coeFn

theorem exceptionalIndicator_gaussian_integral_le (k : ℕ)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ) (β d b : ℝ)
    {w : ℝ≥0} (hw : 0 < w) :
    ∫ y in GaussianBall.ouDomain (k + 1), ProductGaussian.density (k + 1) w y *
      exceptionalIndicator k hψ β d b y ≤
      (ProductGaussian.probability (k + 1) w).real
        (CoreMass.exceptional ψ β d b) := by
  let n : ℕ := k + 1
  have hn : 0 < n := by simp [n]
  let D : Set (Space n) := GaussianBall.ouDomain n
  let W : WeightedSobolev.Weight D := GaussianBall.ouWeight hn
  let E : Set (Space n) := CoreMass.exceptional ψ β d b
  have hD : MeasurableSet D := (GaussianBall.ouDomain_open n).measurableSet
  have hE : MeasurableSet E := exceptional_measurable hψ β d b
  letI : IsFiniteMeasure (volume.restrict D) :=
    ⟨by simpa using (GaussianBall.ouDomain_bounded n).measure_lt_top (μ := volume)⟩
  have hfeW : ⇑(exceptionalIndicator k hψ β d b) =ᵐ[W.measure]
      E.indicator (fun _ => (1 : ℝ)) := exceptionalIndicator_ae k hψ β d b
  have hfeD := W.ae_iff.mp hfeW
  have heq : (∫ y in D, ProductGaussian.density n w y *
      exceptionalIndicator k hψ β d b y) =
      ∫ y in E ∩ D, ProductGaussian.density n w y := by
    calc
      _ = ∫ y in D, ProductGaussian.density n w y *
          E.indicator (fun _ => (1 : ℝ)) y := by
        apply integral_congr_ae
        filter_upwards [hfeD] with y hy
        rw [hy]
      _ = ∫ y in D, E.indicator (ProductGaussian.density n w) y := by
        apply integral_congr_ae
        filter_upwards [] with y
        by_cases hy : y ∈ E <;> simp [hy]
      _ = ∫ y in E ∩ D, ProductGaussian.density n w y := by
        rw [integral_indicator hE, Measure.restrict_restrict hE]
  have hresult : (∫ y in D, ProductGaussian.density n w y *
      exceptionalIndicator k hψ β d b y) ≤
      (ProductGaussian.probability n w).real E := by
    rw [heq]
    rw [← productGaussian_real_eq_setIntegral hw.ne' (hE.inter hD)]
    exact measureReal_mono inter_subset_left
  simpa only [n, D, E] using hresult

/-- The restricted Gaussian mass of heat evolved from the exceptional set is
uniformly exponentially small, under the three actual statistic bounds. -/
theorem exceptional_neumannHeat_pairing (k : ℕ) (L : ℝ≥0)
    (hL : LipschitzOnWith L
      (GaussianBall.potential (k + 1) (GaussianBall.radius (k + 1)))
      (GaussianBall.ouDomain (k + 1)))
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ) {M : ℝ} (hM : ∀ r, |ψ r| ≤ M)
    {β d : ℝ} (hβ : 0 < β) (hd : 0 < d)
    (hneg : ∀ w ∈ Icc (1 / 2 : ℝ≥0) 1,
      (∫ r, ψ r ∂gaussianReal 0 w) ≤ -β)
    (hexcess : ∀ w ∈ Icc (1 / 2 : ℝ≥0) 1,
      d ≤ ∫ r, Clipping.excess r ∂gaussianReal 0 w)
    (b : ℝ) {v : ℝ≥0} (hv : v ∈ Icc (1 / 2) 1) (s : ℝ≥0) :
    (∫ y in GaussianBall.ouDomain (k + 1), ProductGaussian.density (k + 1) v y *
      WeightedSobolev.neumannHeat (GaussianBall.ouWeight (n := k + 1) (by omega))
        (by omega) (GaussianBall.ouDomain_open (k + 1))
        (GaussianBall.ouDomain_bounded (k + 1))
        (GaussianBall.ouDomain_convex (k + 1))
        (GaussianBall.ouDomain_nonempty (by omega)) s
        (exceptionalIndicator k hψ β d b) y) ≤
      6 * Real.exp (-GaussianStatistics.concentrationRate M
        (uniformDeviation β d) * ((k + 1 : ℕ) : ℝ)) := by
  have hf : ∀ᵐ y ∂(GaussianBall.ouWeight (n := k + 1) (by omega)).measure,
      0 ≤ exceptionalIndicator k hψ β d b y := by
    filter_upwards [exceptionalIndicator_ae k hψ β d b] with y hy
    rw [hy]
    by_cases hye : y ∈ CoreMass.exceptional ψ β d b <;> simp [hye]
  have hi := gaussian_neumannHeat_pairing k L hL hv s
    (exceptionalIndicator k hψ β d b) hf
  have hvR : (v : ℝ) ∈ Icc (1 / 2) 1 := by exact_mod_cast hv
  have hflowR := varianceFlow_mem_Icc hvR s.coe_nonneg
  have hflow : varianceFlowNNReal v s ∈ Icc (1 / 2 : ℝ≥0) 1 := by
    have hc := coe_varianceFlowNNReal hv (t := s)
    constructor
    · exact_mod_cast (show (1 / 2 : ℝ) ≤ (varianceFlowNNReal v s : ℝ) by
        rw [hc]
        exact hflowR.1)
    · exact_mod_cast (show (varianceFlowNNReal v s : ℝ) ≤ 1 by
        rw [hc]
        exact hflowR.2)
  have hright := exceptionalIndicator_gaussian_integral_le k hψ β d b
    (lt_of_lt_of_le (by norm_num) hflow.1)
  have hprob := productGaussian_exceptional_probability (n := k + 1) (by omega)
    hψ.continuous.measurable hM hflow hβ hd (hneg _ hflow) (hexcess _ hflow) b
  exact hi.trans (hright.trans hprob)

/-- The actual compactly supported detector supplies the exceptional set in
the Gaussian-pairing estimate, with constants uniform in variance and time. -/
theorem detector_exceptional_neumannHeat_pairing (k : ℕ) (L : ℝ≥0)
    (hL : LipschitzOnWith L
      (GaussianBall.potential (k + 1) (GaussianBall.radius (k + 1)))
      (GaussianBall.ouDomain (k + 1)))
    (astar : ℝ) {δ : ℝ} (hδ : 0 < δ) (b : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (v : ℝ≥0), v ∈ Icc (1 / 2) 1 → ∀ s : ℝ≥0,
      (∫ y in GaussianBall.ouDomain (k + 1), ProductGaussian.density (k + 1) v y *
        WeightedSobolev.neumannHeat (GaussianBall.ouWeight (n := k + 1) (by omega))
          (by omega) (GaussianBall.ouDomain_open (k + 1))
          (GaussianBall.ouDomain_bounded (k + 1))
          (GaussianBall.ouDomain_convex (k + 1))
          (GaussianBall.ouDomain_nonempty (by omega)) s
          (exceptionalIndicator k
            ((Detector.testFunction_properties astar hδ).2.1.of_le (by simp))
            (Detector.gaussianMargin (Detector.width astar δ))
            GaussianStatistics.baselineExcess b) y) ≤
        6 * Real.exp (-c * ((k + 1 : ℕ) : ℝ)) := by
  let ψ : ℝ → ℝ := Detector.testFunction astar δ hδ
  have hpsiTop : ContDiff ℝ ∞ ψ := (Detector.testFunction_properties astar hδ).2.1
  have hψ : ContDiff ℝ 1 ψ := hpsiTop.of_le (by simp)
  have hcompact : HasCompactSupport ψ := (Detector.testFunction_properties astar hδ).2.2.1
  obtain ⟨M, hM⟩ := hψ.continuous.bounded_above_of_compact_support hcompact
  have hMabs : ∀ r, |ψ r| ≤ M := by
    intro r
    simpa only [Real.norm_eq_abs] using hM r
  let β : ℝ := Detector.gaussianMargin (Detector.width astar δ)
  let d : ℝ := GaussianStatistics.baselineExcess
  have hβ : 0 < β := Detector.gaussianMargin_pos (Detector.width_conditions astar hδ).1
  have hd : 0 < d := GaussianStatistics.baselineExcess_pos
  let c : ℝ := GaussianStatistics.concentrationRate M (uniformDeviation β d)
  have hc : 0 < c := GaussianStatistics.concentrationRate_pos M (uniformDeviation_pos hβ hd)
  refine ⟨c, hc, ?_⟩
  intro v hv s
  have hbound := exceptional_neumannHeat_pairing k L hL hψ hMabs hβ hd
    (fun w hw => Detector.testFunction_gaussian astar hδ hw)
    (fun w hw => GaussianStatistics.excess_mean_ge_baseline hw.1 hw.2) b hv s
  simpa only [ψ, β, d, c] using hbound

end HotSpots.GaussianPairing
