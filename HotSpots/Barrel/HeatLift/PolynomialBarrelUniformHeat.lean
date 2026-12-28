import HotSpots.Barrel.HeatLift.PolynomialBarrelHeatPullback
import HotSpots.Barrel.HeatLift.PolynomialBarrelHeatResidual
import HotSpots.Barrel.OuterTrace.BarrelExponentialEssential
import HotSpots.Barrel.HeatLift.DetailedHeatLift

/-! Actual fixed-pullback data for the selected polynomial barrels.  This
module connects the oriented spectral sequence and its continuous radial
representatives to the ordinary base heat comparison. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
open MeasureTheory Set Filter Metric
open scoped Topology NNReal ENNReal

namespace HotSpots.Barrel.PolynomialBase

open WeightedSobolev

variable {k : ℕ} {D : Set (Space k)} (B : PolynomialBase D)

/-- A fixed choice of unit direction in a positive-dimensional fiber. -/
def fiberAxis (p : ℕ) (hp : 0 < p) : Space p :=
  EuclideanSpace.single ⟨0, hp⟩ 1

@[simp] theorem fiberAxis_norm (p : ℕ) (hp : 0 < p) :
    ‖fiberAxis p hp‖ = 1 := by
  simp [fiberAxis]

/-- The radius-normalized pullback into a polynomial barrel closure. -/
def fixedAssembly (p : ℕ) (hp : 0 < p) (T : ℝ)
    (z : Space k × ℝ) : Space (k + p) :=
  (coordinates k p).symm
    (z.1, (radius p T B.potential z.1 * z.2) • fiberAxis p hp)

theorem fixedAssembly_base (p : ℕ) (hp : 0 < p) (T : ℝ)
    (z : Space k × ℝ) :
    baseMap k p (fixedAssembly B p hp T z) = z.1 := by
  change ((coordinates k p) ((coordinates k p).symm
    (z.1, (radius p T B.potential z.1 * z.2) • fiberAxis p hp))).1 = z.1
  rw [(coordinates k p).apply_symm_apply]

theorem fixedAssembly_fiber (p : ℕ) (hp : 0 < p) (T : ℝ)
    (z : Space k × ℝ) :
    fiberMap k p (fixedAssembly B p hp T z) =
      (radius p T B.potential z.1 * z.2) • fiberAxis p hp := by
  change ((coordinates k p) ((coordinates k p).symm
    (z.1, (radius p T B.potential z.1 * z.2) • fiberAxis p hp))).2 = _
  rw [(coordinates k p).apply_symm_apply]

theorem fixedAssembly_mem_closure {T : ℝ} (hT : 0 < T)
    (p : ℕ) (hp : 0 < p) (hMp : 2 * B.M < (p : ℝ))
    {z : Space k × ℝ} (hz : z ∈ fixedPullback B) :
    fixedAssembly B p hp T z ∈
      closure (Barrel.domain p D (radius p T B.potential)) := by
  rw [Barrel.domain_closure p (radius_continuousOn p T B.continuous)
    (B.radius_positive hT p hp hMp)]
  change ((coordinates k p) (fixedAssembly B p hp T z)).1 ∈ closure D ∧
    ‖((coordinates k p) (fixedAssembly B p hp T z)).2‖ ≤
      radius p T B.potential ((coordinates k p) (fixedAssembly B p hp T z)).1
  rw [show (coordinates k p) (fixedAssembly B p hp T z) =
      (z.1, (radius p T B.potential z.1 * z.2) • fiberAxis p hp) by
    exact (coordinates k p).apply_symm_apply _]
  constructor
  · exact hz.1
  · simp only [Prod.fst]
    rw [norm_smul, fiberAxis_norm, mul_one, Real.norm_eq_abs,
      abs_mul, abs_of_pos (B.radius_positive hT p hp hMp z.1 hz.1),
      abs_of_nonneg hz.2.1]
    exact mul_le_of_le_one_right
      (B.radius_positive hT p hp hMp z.1 hz.1).le hz.2.2

theorem fixedAssembly_continuousOn {T : ℝ} (p : ℕ) (hp : 0 < p) :
    ContinuousOn (fixedAssembly B p hp T) (fixedPullback B) := by
  have hscalar : ContinuousOn
      (fun z : Space k × ℝ => radius p T B.potential z.1 * z.2)
      (fixedPullback B) :=
    ((radius_continuousOn p T B.continuous).comp continuousOn_fst
      (fun z hz => hz.1)).mul continuousOn_snd
  have hfiber : ContinuousOn
      (fun z : Space k × ℝ =>
        (radius p T B.potential z.1 * z.2) • fiberAxis p hp)
      (fixedPullback B) := by
    change ContinuousOn
      ((fun z : Space k × ℝ => radius p T B.potential z.1 * z.2) •
        (fun _ : Space k × ℝ => fiberAxis p hp)) (fixedPullback B)
    exact hscalar.smul continuousOn_const
  exact (coordinates k p).symm.continuous.comp_continuousOn
    (continuousOn_fst.prodMk hfiber)

/-- The continuous representative of the selected eigenfunction on the
fixed pullback. -/
def actualPullback {T : ℝ} {hT : 0 < T} {u : graph B.weight}
    (A : ActualSpectralLimit B hT u) {phi : Space k → ℝ}
    (U : UniformTraceData B A phi)
    (n : ℕ) (z : Space k × ℝ) : ℝ :=
  (U.profile n).full
    (fixedAssembly B (A.tail.family.p (n + U.start))
      (A.tail.family.p_pos (n + U.start)) T z)

theorem actualPullback_continuousOn {T : ℝ} {hT : 0 < T}
    {u : graph B.weight} (A : ActualSpectralLimit B hT u)
    {phi : Space k → ℝ} (U : UniformTraceData B A phi) (n : ℕ) :
    ContinuousOn (actualPullback B A U n) (fixedPullback B) :=
  (U.profile n).full_lipschitz.continuous.comp_continuousOn
    (fixedAssembly_continuousOn B _ _)

def fiberSphere (p : ℕ) (hp : 0 < p) : Polar.UnitSphere p :=
  ⟨fiberAxis p hp, by
    rw [mem_sphere_zero_iff_norm]
    exact fiberAxis_norm p hp⟩

theorem actualPullback_outer {T : ℝ} {hT : 0 < T}
    {u : graph B.weight} (A : ActualSpectralLimit B hT u)
    {phi : Space k → ℝ} (U : UniformTraceData B A phi) (n : ℕ)
    {x : Space k} (hx : x ∈ closure D) :
    actualPullback B A U n (x, 1) =
      TraceProfile.outer (B := B) A (U.profile n) x := by
  let j := n + U.start
  let p := A.tail.family.p j
  let hp : 0 < p := A.tail.family.p_pos j
  let R := A.tail.family.R j
  let r : Polar.PositiveRadius :=
    ⟨R x, B.radius_positive hT p hp (A.tail.large j) x hx⟩
  let theta : Polar.UnitSphere p := fiberSphere p hp
  have hmem : fixedAssembly B p hp T (x, 1) ∈
      closure (Barrel.domain p D R) := by
    exact fixedAssembly_mem_closure B hT p hp (A.tail.large j) ⟨hx, by norm_num⟩
  have hassembly : angularAssembly k p ((x, r), theta) =
      fixedAssembly B p hp T (x, 1) := by
    apply (coordinates k p).injective
    rw [angularAssembly_coordinates]
    change (x, (R x) • (theta : Space p)) =
      (coordinates k p) (fixedAssembly B p hp T (x, 1))
    rw [show (coordinates k p) (fixedAssembly B p hp T (x, 1)) =
      (x, (R x * 1) • fiberAxis p hp) by
        exact (coordinates k p).apply_symm_apply _]
    simp only [mul_one, theta, fiberSphere]
  have hrad := (U.profile n).radial_pointwise _ hmem
  have hmean := physicalMean_angularAssembly (U.profile n).full (x, r) theta
  dsimp only [actualPullback]
  change (U.profile n).full (fixedAssembly B p hp T (x, 1)) =
    physicalMean (U.profile n).full (x, R x)
  rw [← hrad, ← hassembly, ← hmean]

def baseProfile (phi : Space k → ℝ) (hphi : ContinuousOn phi (closure D)) :
    C(closure D, ℝ) :=
  ⟨fun x => phi x, continuousOn_iff_continuous_restrict.mp hphi⟩

@[simp] theorem baseProfile_apply (phi : Space k → ℝ)
    (hphi : ContinuousOn phi (closure D)) (x : closure D) :
    baseProfile (D := D) phi hphi x = phi x := rfl

section Heat

variable [CompactSpace (closure D)]
  [IsFiniteMeasure (volume.restrict D)]

theorem ordinaryHeat_eq_baseHeat (t : ℝ≥0) (ht : 0 < t)
    (phi : C(closure D, ℝ)) :
    OrdinaryNeumann.heat B.dimension B.domain (t : ℝ) phi =
      baseHeat B t phi := by
  dsimp only [OrdinaryNeumann.heat, baseHeat]
  have h := continuousHeatJet_zero (OrdinaryNeumann.weight D) B.dimension
    B.domain.2.1 B.domain.2.2.1 B.domain.2.2.2 B.domain.1
    (OrdinaryNeumann.zero_lipschitz D)
    (OrdinaryNeumann.zero_convex (D := D) B.domain)
    (OrdinaryNeumann.zero_density D) t ht
    (closureInput (OrdinaryNeumann.weight D) B.domain.2.1
      B.domain.2.2.1 phi)
  simpa only [continuousNeumannHeat, dif_pos ht,
    ContinuousLinearMap.comp_apply] using h

theorem lift_fixedAssembly {T eps : ℝ} (hT : 0 < T) (heps : 0 < eps)
    (p : ℕ) (hp : 0 < p) (hMp : 2 * B.M < (p : ℝ))
    (lam : ℝ) (phi : C(closure D, ℝ)) {z : Space k × ℝ}
    (hz : z ∈ fixedPullback B) :
    OrdinaryNeumann.lift B.dimension B.domain p lam eps T phi
        (fixedAssembly B p hp T z) =
      shiftedPullbackHeat B lam eps phi
        (pullbackTime p T (radius p T B.potential)) z := by
  have htau : radialTime p T
      (fiberMap k p (fixedAssembly B p hp T z)) =
      pullbackTime p T (radius p T B.potential) z := by
    dsimp only [radialTime, pullbackTime]
    rw [fixedAssembly_fiber, norm_smul, fiberAxis_norm, mul_one,
      Real.norm_eq_abs, abs_mul,
      abs_of_pos (B.radius_positive hT p hp hMp z.1 hz.1),
      abs_of_nonneg hz.2.1, mul_pow]
  have htau0 : 0 ≤ pullbackTime p T (radius p T B.potential) z :=
    pullbackTime_nonneg B hT p hp hMp hz
  let t : ℝ≥0 :=
    ⟨pullbackTime p T (radius p T B.potential) z + eps,
      add_nonneg htau0 heps.le⟩
  have ht : 0 < t := by exact add_pos_of_nonneg_of_pos htau0 heps
  have hheat := ordinaryHeat_eq_baseHeat (B := B) t ht phi
  dsimp only [OrdinaryNeumann.lift, ProductCylinder.timeLift]
  rw [fixedAssembly_base, htau, OrdinaryNeumann.value_formula]
  rw [closureExtend_apply _ hz.1]
  dsimp only [ContinuousMap.smul_apply, smul_eq_mul, shiftedPullbackHeat,
    shiftedHeatProfile]
  rw [closureExtend_apply _ hz.1]
  have htcoe : (t : ℝ) =
      pullbackTime p T (radius p T B.potential) z + eps := rfl
  rw [show OrdinaryNeumann.heat B.dimension B.domain
      (pullbackTime p T (radius p T B.potential) z + eps) phi =
      baseHeat B t phi by simpa only [htcoe] using hheat]
  have hte : Real.toNNReal
      (pullbackTime p T (radius p T B.potential) z + eps) = t := by
    apply NNReal.eq
    simpa only [Real.coe_toNNReal _ (add_nonneg htau0 heps.le)] using htcoe.symm
  rw [hte]

/-- The ordinary radial heat lift has the same outer value in every fiber
direction, so the fixed axis loses no boundary information. -/
theorem lift_outer_direction {T eps : ℝ} (hT : 0 < T)
    (p : ℕ) (hp : 0 < p) (hMp : 2 * B.M < (p : ℝ))
    (lam : ℝ) (phi : C(closure D, ℝ)) {x : Space k}
    (hx : x ∈ closure D) (theta : Polar.UnitSphere p) :
    OrdinaryNeumann.lift B.dimension B.domain p lam eps T phi
        ((coordinates k p).symm
          (x, radius p T B.potential x • (theta : Space p))) =
      OrdinaryNeumann.lift B.dimension B.domain p lam eps T phi
        (fixedAssembly B p hp T (x, 1)) := by
  have htheta : ‖(theta : Space p)‖ = 1 :=
    mem_sphere_zero_iff_norm.mp theta.property
  have htau : radialTime p T (fiberMap k p
      ((coordinates k p).symm
        (x, radius p T B.potential x • (theta : Space p)))) =
      radialTime p T (fiberMap k p
        (fixedAssembly B p hp T (x, 1))) := by
    dsimp only [radialTime]
    congr 2
    rw [fiberMap_apply, (coordinates k p).apply_symm_apply,
      fixedAssembly_fiber, norm_smul, norm_smul, fiberAxis_norm, htheta]
    simp only [Real.norm_eq_abs,
      abs_of_pos (B.radius_positive hT p hp hMp x hx), mul_one]
  have hbase : baseMap k p ((coordinates k p).symm
      (x, radius p T B.potential x • (theta : Space p))) =
      baseMap k p (fixedAssembly B p hp T (x, 1)) := by
    rw [baseMap_apply, (coordinates k p).apply_symm_apply,
      fixedAssembly_base]
  dsimp only [OrdinaryNeumann.lift, ProductCylinder.timeLift]
  rw [htau, hbase]

theorem shiftedPullbackHeat_limit_outer {T eps : ℝ} (heps : 0 ≤ eps)
    (lam : ℝ) (phi : C(closure D, ℝ)) {x : Space k}
    (hx : x ∈ closure D) :
    shiftedPullbackHeat B lam eps phi (limitTime T) (x, 1) =
      baseHeat B ⟨eps, heps⟩ phi ⟨x, hx⟩ := by
  simp only [shiftedPullbackHeat, shiftedHeatProfile, limitTime, one_pow,
    sub_self, mul_zero, Real.toNNReal_of_nonneg heps, zero_add,
    Real.exp_zero, one_mul, closureExtend_apply _ hx]
  congr

theorem pullbackHeat_limit_outer {T : ℝ} (lam : ℝ)
    (phi : C(closure D, ℝ)) {x : Space k} (hx : x ∈ closure D) :
    pullbackHeat B lam phi (limitTime T) (x, 1) = phi ⟨x, hx⟩ := by
  simp only [pullbackHeat, heatProfile, limitTime, one_pow, sub_self,
    mul_zero, Real.toNNReal_zero, Real.exp_zero, one_mul,
    closureExtend_apply _ hx, baseHeat]
  rw [continuousNeumannHeat_zero]
  rfl

/-- The displayed regularized residual is continuous on the actual barrel
closure, so its pointwise bound is available as an admissible weak residual. -/
theorem regularized_residual_continuousOn {T eps : ℝ} (hT : 0 < T)
    (heps : 0 < eps) (p : ℕ) (hp : 0 < p)
    (hMp : 2 * B.M < (p : ℝ)) (lam lamp : ℝ)
    (phi : C(closure D, ℝ)) :
    ContinuousOn (fun z => (lam - lamp) *
      OrdinaryNeumann.lift B.dimension B.domain p lam eps T phi z -
      OrdinaryNeumann.correction B.dimension B.domain p lam eps T phi z)
      (closure (Barrel.domain p D (radius p T B.potential))) := by
  letI : NeZero p := ⟨hp.ne'⟩
  obtain ⟨_, ⟨M, hLift⟩, _, _⟩ :=
    B.heat_residual hT hp hMp lam heps phi
  have hpos : ∀ t ∈ Icc (0 : ℝ) T, 0 < t + eps := by
    intro t ht
    linarith [ht.1]
  have hsecond := (regularizedHeatJets_continuousOn
    (OrdinaryNeumann.weight D) B.dimension B.domain.2.1 B.domain.2.2.1
    B.domain.2.2.2 B.domain.1 (OrdinaryNeumann.zero_lipschitz D)
    (OrdinaryNeumann.zero_convex (D := D) B.domain)
    (OrdinaryNeumann.zero_density D) lam eps
    (closureInput (OrdinaryNeumann.weight D) B.domain.2.1
      B.domain.2.2.1 phi) hpos).2.2
  let C : ℝ≥0 := ⟨Real.sqrt (2 * T * p), Real.sqrt_nonneg _⟩
  have hC2 : (C : ℝ) ^ 2 = 2 * T * p := by
    change Real.sqrt (2 * T * p) ^ 2 = 2 * T * p
    rw [Real.sq_sqrt (by positivity)]
  have htime : MapsTo (radialTime p T) (closedBall 0 (C : ℝ)) (Icc 0 T) := by
    intro w hw
    have hn : ‖w‖ ≤ (C : ℝ) := by
      simpa only [mem_closedBall, dist_zero_right] using hw
    have hs : ‖w‖ ^ 2 ≤ 2 * (p : ℝ) * (T + 0) := by
      calc
        ‖w‖ ^ 2 ≤ (C : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hn 2
        _ = 2 * (p : ℝ) * (T + 0) := by rw [hC2]; ring
    simpa only [neg_zero] using (radialTime_mem_strip hp T 0 hs)
  have htimeC : ContinuousOn (radialTime p T) (closedBall 0 (C : ℝ)) :=
    (radialTime_contDiff p T).continuous.continuousOn
  have hsecondLift : ContinuousOn
      (ProductCylinder.timeLift
        (fun t => OrdinaryNeumann.second B.dimension B.domain lam eps t phi)
        (radialTime p T))
      (ProductCylinder.domain (closure D) (closedBall 0 (C : ℝ))) := by
    exact ProductCylinder.timeLift_continuousOn (Subset.rfl) hsecond htimeC htime
  have hclosure : closure (Barrel.domain p D (radius p T B.potential)) ⊆
      ProductCylinder.domain (closure D) (closedBall 0 (C : ℝ)) := by
    rw [Barrel.domain_closure p (radius_continuousOn p T B.continuous)
      (B.radius_positive hT p hp hMp)]
    intro z hz
    refine ⟨hz.1, ?_⟩
    rw [mem_closedBall, dist_zero_right]
    exact hz.2.trans (radius_le_scale p T (B.bounds _ hz.1).1)
  have hcorrection : ContinuousOn
      (OrdinaryNeumann.correction B.dimension B.domain p lam eps T phi)
      (closure (Barrel.domain p D (radius p T B.potential))) := by
    exact ((by fun_prop : Continuous (fun z : Space (k + p) =>
      ‖fiberMap k p z‖ ^ 2 / (p : ℝ) ^ 2)).continuousOn.mul
        hsecondLift).mono hclosure
  exact (hLift.continuousOn.const_mul (lam - lamp)).sub hcorrection

/-- The exact normalized weak residual and the outer trace comparison imply
the pointwise mixed-barrier estimate for an actual barrel eigenfunction. -/
theorem eigen_regularized_heat_bound {T : ℝ} (hT : 0 < T)
    (p : ℕ) [NeZero p] (hp : 0 < p) (hMp : 2 * B.M < (p : ℝ))
    {lamp lam L c eps delta eta : ℝ}
    (hL : 0 ≤ L) (hc : L + 1 < c)
    (hgap : L < (p : ℝ) / (8 * T))
    (hlarge : 2 * c ^ 2 * T / p ≤ c - L - 1)
    (hlamp : lamp ≤ L) (heps : 0 < eps)
    (phi : C(closure D, ℝ))
    (e : graph (B.barrelWeight hT p hp hMp))
    (he : IsFormEigenfunction (B.barrelWeight hT p hp hMp) lamp e)
    {F : Space (k + p) → ℝ}
    (hF : ContinuousOn F
      (closure (Barrel.domain p D (radius p T B.potential))))
    (hFrep : scalarMap (B.barrelWeight hT p hp hMp) e =ᵐ[
      (B.barrelWeight hT p hp hMp).measure] F)
    (hdelta : 0 ≤ delta) (heta : 0 ≤ eta)
    (houter : ∀ᵐ y ∂rayParameterMeasure p D (radius p T B.potential)
        (B.barrelDensity hT p hp hMp).ennDensity,
      |(B.heatOuterTrace hT p hp hMp e) y -
        OrdinaryNeumann.lift B.dimension B.domain p lam eps T phi
          ((coordinates k p).symm
            (y.1, radius p T B.potential y.1 • (y.2 : Space p)))| ≤ delta)
    (hres : ∀ z ∈ closure (Barrel.domain p D (radius p T B.potential)),
      |(lam - lamp) *
        OrdinaryNeumann.lift B.dimension B.domain p lam eps T phi z -
        OrdinaryNeumann.correction B.dimension B.domain p lam eps T phi z| ≤ eta) :
    ∀ z ∈ closure (Barrel.domain p D (radius p T B.potential)),
      |F z - OrdinaryNeumann.lift B.dimension B.domain p lam eps T phi z| ≤
        Real.exp (c * T) * (delta + eta) := by
  letI : IsProbabilityMeasure (weightedVolume p D (radius p T B.potential)
      (B.barrelDensity hT p hp hMp).ennDensity) :=
    B.barrel_probability hT p hp hMp
  let C : ℝ≥0 := ⟨Real.sqrt (2 * T * p), Real.sqrt_nonneg _⟩
  have hbound : ∀ x ∈ D, radius p T B.potential x ≤ C := by
    intro x hx
    change radius p T B.potential x ≤ Real.sqrt (2 * T * p)
    exact radius_le_scale p T (B.bounds x (subset_closure hx)).1
  have hCT : (C : ℝ) ^ 2 ≤ 2 * T * p := by
    change Real.sqrt (2 * T * p) ^ 2 ≤ 2 * T * p
    rw [Real.sq_sqrt (by positivity)]
  let V := B.barrelWeight hT p hp hMp
  let Tr := B.heatOuterTrace hT p hp hMp
  obtain ⟨hH, ⟨M, hHLip⟩, hHtrace, hHweak⟩ :=
    B.heat_residual_normalized hT hp hMp lam heps phi
  let Hgraph : graph V := ofHasH1Gradient V hH
  let zgraph : graph V := e - Hgraph
  let H : Space (k + p) → ℝ :=
    OrdinaryNeumann.lift B.dimension B.domain p lam eps T phi
  have hztrace : ∀ᵐ y ∂rayParameterMeasure p D (radius p T B.potential)
      (B.barrelDensity hT p hp hMp).ennDensity,
      |Tr zgraph y| ≤ delta := by
    have hsub : Tr zgraph = Tr e - Tr Hgraph := by
      exact map_sub Tr e Hgraph
    rw [hsub]
    filter_upwards [Lp.coeFn_sub (Tr e) (Tr Hgraph), houter, hHtrace]
      with y hy hyo hyH
    rw [hy]
    change |Tr e y - Tr Hgraph y| ≤ delta
    have hyH' : Tr Hgraph y =
        OrdinaryNeumann.lift B.dimension B.domain p lam eps T phi
          ((coordinates k p).symm
            (y.1, radius p T B.potential y.1 • (y.2 : Space p))) := by
      simpa only [Tr, Hgraph, V] using hyH
    rw [hyH']
    simpa only [Tr] using hyo
  have hzweak (v : Barrel.outerMixedSpace hp
      (B.barrelDensity hT p hp hMp) B.domain.2.1
      (radius_continuousOn p T B.continuous) B.domain
      (radius_concave B.convex p T)
      (B.radius_positive hT p hp hMp)
      hbound)
      (hv : ∀ᵐ x ∂V.measure, 0 ≤ scalarMap V v.val x) :
      |energy V zgraph v.val - lamp *
        inner ℝ (scalarMap V zgraph) (scalarMap V v.val)| ≤
        eta * ∫ x, scalarMap V v.val x ∂V.measure := by
    have heqE : energy V e v.val =
        lamp * inner ℝ (scalarMap V e) (scalarMap V v.val) := by
      calc
        energy V e v.val = Variational.energy (scalarMap V) e v.val :=
          (variational_energy V e v.val).symm
        _ = lamp * inner ℝ (scalarMap V e) (scalarMap V v.val) := by
          simpa only [V] using he.2 v.val
    let r : Space (k + p) → ℝ := fun x =>
      (lam - lamp) * H x -
        OrdinaryNeumann.correction B.dimension B.domain p lam eps T phi x
    have heqH : energy V Hgraph v.val - lamp *
        inner ℝ (scalarMap V Hgraph) (scalarMap V v.val) =
        ∫ x, r x * scalarMap V v.val x ∂V.measure := by
      simpa [V, Hgraph, H, r] using hHweak lamp v.val v.property
    have hrMeas : AEStronglyMeasurable r V.measure := by
      apply AEStronglyMeasurable.mono_ac V.absolutelyContinuous
      have hcR := regularized_residual_continuousOn B hT heps p hp hMp lam lamp phi
      exact (hcR.mono subset_closure).aestronglyMeasurable
        (Barrel.domain_open p B.domain.2.1
          (radius_continuousOn p T B.continuous)).measurableSet
    have hqInt : Integrable (scalarMap V v.val) V.measure :=
      (Lp.memLp (scalarMap V v.val)).integrable (by norm_num)
    have hrInt : Integrable (fun x => r x * scalarMap V v.val x) V.measure := by
      apply Integrable.mono' (hqInt.norm.const_mul eta)
      · exact hrMeas.mul (Lp.memLp (scalarMap V v.val)).1
      · filter_upwards [V.ae_iff.mpr
          (ae_restrict_mem (Barrel.domain_open p B.domain.2.1
            (radius_continuousOn p T B.continuous)).measurableSet), hv]
          with x hxK hxq
        simpa only [r, Real.norm_eq_abs, abs_mul, abs_of_nonneg hxq] using
          mul_le_mul_of_nonneg_right (hres x (subset_closure hxK)) hxq
    have hpoint : ∀ᵐ x ∂V.measure,
        |r x * scalarMap V v.val x| ≤ eta * scalarMap V v.val x := by
      filter_upwards [V.ae_iff.mpr
          (ae_restrict_mem (Barrel.domain_open p B.domain.2.1
            (radius_continuousOn p T B.continuous)).measurableSet), hv]
        with x hxK hxq
      rw [abs_mul, abs_of_nonneg hxq]
      exact mul_le_mul_of_nonneg_right (hres x (subset_closure hxK)) hxq
    have hint : |∫ x, r x * scalarMap V v.val x ∂V.measure| ≤
        eta * ∫ x, scalarMap V v.val x ∂V.measure := by
      calc
        |∫ x, r x * scalarMap V v.val x ∂V.measure| ≤
            ∫ x, |r x * scalarMap V v.val x| ∂V.measure :=
          abs_integral_le_integral_abs
        _ ≤ ∫ x, eta * scalarMap V v.val x ∂V.measure :=
          integral_mono_ae hrInt.abs (hqInt.const_mul eta) hpoint
        _ = eta * ∫ x, scalarMap V v.val x ∂V.measure := by
          exact integral_const_mul eta (fun x => scalarMap V v.val x)
    have hform : energy V zgraph v.val - lamp *
        inner ℝ (scalarMap V zgraph) (scalarMap V v.val) =
        -(∫ x, r x * scalarMap V v.val x ∂V.measure) := by
      change energy V (e - Hgraph) v.val - lamp *
          inner ℝ (scalarMap V (e - Hgraph)) (scalarMap V v.val) = _
      calc
        _ = -(energy V Hgraph v.val - lamp *
            inner ℝ (scalarMap V Hgraph) (scalarMap V v.val)) := by
          rw [show energy V (e - Hgraph) v.val =
              energy V e v.val - energy V Hgraph v.val by
            simp only [energy, map_sub, inner_sub_left],
            map_sub, inner_sub_left, heqE]
          ring
        _ = _ := congrArg Neg.neg heqH
    rw [hform, abs_neg]
    exact hint
  have hrepH := scalar_ofHasH1Gradient V hH
  have hzscalar : scalarMap V zgraph =
      scalarMap V e - scalarMap V Hgraph := by
    dsimp only [zgraph]
    exact map_sub (scalarMap V) e Hgraph
  have hzrep : scalarMap V zgraph =ᵐ[V.measure] fun x => F x - H x := by
    rw [hzscalar]
    filter_upwards [Lp.coeFn_sub (scalarMap V e) (scalarMap V Hgraph),
      hFrep, hrepH] with x hsub hxF hxH
    rw [hsub]
    change scalarMap V e x - scalarMap V Hgraph x = F x - H x
    have hxF' : scalarMap V e x = F x := by simpa only [V] using hxF
    have hxH' : scalarMap V Hgraph x = H x := by
      simpa only [Hgraph, H] using hxH
    rw [hxF', hxH']
  exact Barrel.exponential_residual_continuous hp
    (B.barrelDensity hT p hp hMp) B.domain.2.1
    (radius_continuousOn p T B.continuous) B.domain
    (radius_concave B.convex p T) (B.radius_positive hT p hp hMp)
    hbound hT hL hc hCT hgap hlarge hlamp
    hdelta heta zgraph hztrace hzweak
    (hF.sub hHLip.continuousOn) hzrep

def heatEpsilon (m : ℕ) : ℝ≥0 := ((m : ℝ≥0) + 1)⁻¹

theorem heatEpsilon_pos (m : ℕ) : 0 < heatEpsilon m := by
  change 0 < ((m : ℝ≥0) + 1)⁻¹
  positivity

theorem heatEpsilon_tendsto : Tendsto heatEpsilon atTop (𝓝 0) := by
  change Tendsto (fun m : ℕ => ((m : ℝ≥0) + 1)⁻¹) atTop (𝓝 0)
  simpa only [one_div] using
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0))

def regularizedPullback {T : ℝ} {hT : 0 < T} {u : graph B.weight}
    (A : ActualSpectralLimit B hT u) {phi : Space k → ℝ}
    (U : UniformTraceData B A phi) (hphi : ContinuousOn phi (closure D))
    (m n : ℕ) : Space k × ℝ → ℝ :=
  shiftedPullbackHeat B B.value (heatEpsilon m : ℝ)
    (baseProfile phi hphi)
    (pullbackTime (A.tail.family.p (n + U.start)) T
      (A.tail.family.R (n + U.start)))

def unregularizedPullback {T : ℝ} {hT : 0 < T} {u : graph B.weight}
    (A : ActualSpectralLimit B hT u) {phi : Space k → ℝ}
    (U : UniformTraceData B A phi) (hphi : ContinuousOn phi (closure D))
    (n : ℕ) : Space k × ℝ → ℝ :=
  pullbackHeat B B.value (baseProfile phi hphi)
    (pullbackTime (A.tail.family.p (n + U.start)) T
      (A.tail.family.R (n + U.start)))

def limitPullback (T : ℝ) (phi : Space k → ℝ)
    (hphi : ContinuousOn phi (closure D)) : Space k × ℝ → ℝ :=
  pullbackHeat B B.value (baseProfile phi hphi) (limitTime T)

def regularizedLimitPullback (T : ℝ) (phi : Space k → ℝ)
    (hphi : ContinuousOn phi (closure D)) (m : ℕ) : Space k × ℝ → ℝ :=
  shiftedPullbackHeat B B.value (heatEpsilon m : ℝ)
    (baseProfile phi hphi) (limitTime T)

theorem regularizedPullback_continuousOn {T : ℝ} (hT : 0 < T)
    {hT' : 0 < T} {u : graph B.weight} (A : ActualSpectralLimit B hT' u)
    {phi : Space k → ℝ} (U : UniformTraceData B A phi)
    (hphi : ContinuousOn phi (closure D)) (m n : ℕ) :
    ContinuousOn (regularizedPullback B A U hphi m n) (fixedPullback B) := by
  apply shiftedPullbackHeat_continuousOn B hT.le
  · exact pullbackTime_continuousOn B _
  · intro z hz
    exact ⟨pullbackTime_nonneg B hT _ (A.tail.family.p_pos _) (A.tail.large _) hz,
      pullbackTime_le B hT.le _ z⟩

theorem unregularizedPullback_continuousOn {T : ℝ} (hT : 0 < T)
    {hT' : 0 < T} {u : graph B.weight} (A : ActualSpectralLimit B hT' u)
    {phi : Space k → ℝ} (U : UniformTraceData B A phi)
    (hphi : ContinuousOn phi (closure D)) (n : ℕ) :
    ContinuousOn (unregularizedPullback B A U hphi n) (fixedPullback B) := by
  apply pullbackHeat_continuousOn B hT.le
  · exact pullbackTime_continuousOn B _
  · intro z hz
    exact ⟨pullbackTime_nonneg B hT _ (A.tail.family.p_pos _) (A.tail.large _) hz,
      pullbackTime_le B hT.le _ z⟩

theorem limitPullback_continuousOn {T : ℝ} (hT : 0 ≤ T)
    (phi : Space k → ℝ) (hphi : ContinuousOn phi (closure D)) :
    ContinuousOn (limitPullback B T phi hphi) (fixedPullback B) := by
  apply pullbackHeat_continuousOn B hT
  · exact limitTime_continuousOn B T
  · intro z hz
    exact ⟨limitTime_nonneg B hT hz, limitTime_le B hT hz⟩

theorem regularizedLimitPullback_continuousOn {T : ℝ} (hT : 0 ≤ T)
    (phi : Space k → ℝ) (hphi : ContinuousOn phi (closure D)) (m : ℕ) :
    ContinuousOn (regularizedLimitPullback B T phi hphi m) (fixedPullback B) := by
  apply shiftedPullbackHeat_continuousOn B hT
  · exact limitTime_continuousOn B T
  · intro z hz
    exact ⟨limitTime_nonneg B hT hz, limitTime_le B hT hz⟩

def traceError {T : ℝ} {hT : 0 < T} {u : graph B.weight}
    (A : ActualSpectralLimit B hT u) {phi : Space k → ℝ}
    (U : UniformTraceData B A phi) (n : ℕ) : ℝ :=
  uniformError (closure D)
    (TraceProfile.outer (B := B) A (U.profile n)) phi

def shiftedGeometryError {T : ℝ} {hT : 0 < T} {u : graph B.weight}
    (A : ActualSpectralLimit B hT u) {phi : Space k → ℝ}
    (U : UniformTraceData B A phi) (hphi : ContinuousOn phi (closure D))
    (m n : ℕ) : ℝ :=
  uniformError (fixedPullback B) (regularizedPullback B A U hphi m n)
    (regularizedLimitPullback B T phi hphi m)

def pullbackGeometryError {T : ℝ} {hT : 0 < T} {u : graph B.weight}
    (A : ActualSpectralLimit B hT u) {phi : Space k → ℝ}
    (U : UniformTraceData B A phi) (hphi : ContinuousOn phi (closure D))
    (n : ℕ) : ℝ :=
  uniformError (fixedPullback B) (unregularizedPullback B A U hphi n)
    (limitPullback B T phi hphi)

theorem traceError_tendsto {T : ℝ} {hT : 0 < T} {u : graph B.weight}
    (A : ActualSpectralLimit B hT u) {phi : Space k → ℝ}
    (U : UniformTraceData B A phi) (hphi : ContinuousOn phi (closure D)) :
    Tendsto (traceError B A U) atTop (𝓝 0) :=
  uniformError_tendsto_zero_of_tendstoUniformlyOn
    B.domain.2.2.1.isCompact_closure B.domain.1.closure
    (fun n => (U.profile n).outer_lipschitz.continuousOn) hphi U.trace_tendsto

theorem shiftedGeometryError_tendsto {T : ℝ} (hT : 0 < T)
    {u : graph B.weight} (A : ActualSpectralLimit B hT u)
    {phi : Space k → ℝ} (U : UniformTraceData B A phi)
    (hphi : ContinuousOn phi (closure D)) (m : ℕ) :
    Tendsto (shiftedGeometryError B A U hphi m) atTop (𝓝 0) := by
  have htau := pullbackTime_tendsto_uniformly B hT
    (p := fun n => A.tail.family.p (n + U.start))
    (fun n => A.tail.family.p_pos (n + U.start))
    (fun n => A.tail.large (n + U.start))
    (A.tail.family.p_tendsto.comp (tendsto_add_atTop_nat U.start))
  have hconv := shiftedPullbackHeat_tendsto_uniformly B
    (eps := (heatEpsilon m : ℝ)) hT.le B.value (baseProfile phi hphi)
    (fun n z hz => ⟨pullbackTime_nonneg B hT _
      (A.tail.family.p_pos _) (A.tail.large _) hz,
      pullbackTime_le B hT.le _ z⟩)
    (fun z hz => ⟨limitTime_nonneg B hT.le hz, limitTime_le B hT.le hz⟩)
    htau
  exact uniformError_tendsto_zero_of_tendstoUniformlyOn
    (fixedPullback_compact B) (fixedPullback_nonempty B)
    (regularizedPullback_continuousOn B hT A U hphi m)
    (regularizedLimitPullback_continuousOn B hT.le phi hphi m)
    (by
      change TendstoUniformlyOn (fun n => shiftedPullbackHeat B B.value
        (heatEpsilon m : ℝ) (baseProfile phi hphi)
        (pullbackTime (A.tail.family.p (n + U.start)) T
          (A.tail.family.R (n + U.start))))
        (shiftedPullbackHeat B B.value (heatEpsilon m : ℝ)
          (baseProfile phi hphi) (limitTime T)) atTop (fixedPullback B)
      exact hconv)

theorem pullbackGeometryError_tendsto {T : ℝ} (hT : 0 < T)
    {u : graph B.weight} (A : ActualSpectralLimit B hT u)
    {phi : Space k → ℝ} (U : UniformTraceData B A phi)
    (hphi : ContinuousOn phi (closure D)) :
    Tendsto (pullbackGeometryError B A U hphi) atTop (𝓝 0) := by
  have htau := pullbackTime_tendsto_uniformly B hT
    (p := fun n => A.tail.family.p (n + U.start))
    (fun n => A.tail.family.p_pos (n + U.start))
    (fun n => A.tail.large (n + U.start))
    (A.tail.family.p_tendsto.comp (tendsto_add_atTop_nat U.start))
  have hconv := pullbackHeat_tendsto_uniformly B hT.le B.value
    (baseProfile phi hphi)
    (fun n z hz => ⟨pullbackTime_nonneg B hT _
      (A.tail.family.p_pos _) (A.tail.large _) hz,
      pullbackTime_le B hT.le _ z⟩)
    (fun z hz => ⟨limitTime_nonneg B hT.le hz, limitTime_le B hT.le hz⟩)
    htau
  exact uniformError_tendsto_zero_of_tendstoUniformlyOn
    (fixedPullback_compact B) (fixedPullback_nonempty B)
    (unregularizedPullback_continuousOn B hT A U hphi)
    (limitPullback_continuousOn B hT.le phi hphi)
    (by
      change TendstoUniformlyOn (fun n => pullbackHeat B B.value
        (baseProfile phi hphi)
        (pullbackTime (A.tail.family.p (n + U.start)) T
          (A.tail.family.R (n + U.start))))
        (pullbackHeat B B.value (baseProfile phi hphi) (limitTime T))
        atTop (fixedPullback B)
      exact hconv)

def heatShiftError (T : ℝ) (phi : Space k → ℝ)
    (hphi : ContinuousOn phi (closure D)) (m : ℕ) : ℝ :=
  Real.exp ((B.value + 3) * T) *
    ‖baseHeat B (heatEpsilon m) (baseProfile phi hphi) - baseProfile phi hphi‖

theorem heatShiftError_tendsto {T : ℝ} (phi : Space k → ℝ)
    (hphi : ContinuousOn phi (closure D)) :
    Tendsto (heatShiftError B T phi hphi) atTop (𝓝 0) := by
  have hheat : Tendsto (fun m =>
      baseHeat B (heatEpsilon m) (baseProfile phi hphi)) atTop
      (𝓝 (baseProfile phi hphi)) := by
    exact (continuousNeumannHeat_tendsto_zero
      (OrdinaryNeumann.weight D) B.dimension B.domain.2.1 B.domain.2.2.1
      B.domain.2.2.2 B.domain.1 (OrdinaryNeumann.zero_lipschitz D)
      (OrdinaryNeumann.zero_convex (D := D) B.domain)
      (OrdinaryNeumann.zero_density D) (baseProfile phi hphi)).comp
        heatEpsilon_tendsto
  have hdiff : Tendsto (fun m =>
      baseHeat B (heatEpsilon m) (baseProfile phi hphi) - baseProfile phi hphi)
      atTop (𝓝 0) := by
    have hc : Tendsto (fun _ : ℕ => baseProfile phi hphi) atTop
        (𝓝 (baseProfile phi hphi)) := tendsto_const_nhds
    simpa only [Function.comp_apply, sub_self] using hheat.sub hc
  have hnorm : Tendsto (fun m =>
      ‖baseHeat B (heatEpsilon m) (baseProfile phi hphi) - baseProfile phi hphi‖)
      atTop (𝓝 0) := by
    simpa only [norm_zero] using hdiff.norm
  change Tendsto (fun m => Real.exp ((B.value + 3) * T) *
    ‖baseHeat B (heatEpsilon m) (baseProfile phi hphi) - baseProfile phi hphi‖)
    atTop (𝓝 0)
  simpa only [mul_zero] using
    hnorm.const_mul (Real.exp ((B.value + 3) * T))

def residualConstant {T : ℝ} (hT : 0 < T) (phi : Space k → ℝ)
    (hphi : ContinuousOn phi (closure D)) (m : ℕ) : ℝ :=
  Classical.choose (OrdinaryNeumann.residual_uniform_bound B.dimension B.domain
    B.value (heatEpsilon_pos m) hT (baseProfile phi hphi))

theorem residualConstant_nonneg {T : ℝ} (hT : 0 < T)
    (phi : Space k → ℝ) (hphi : ContinuousOn phi (closure D)) (m : ℕ) :
    0 ≤ residualConstant B hT phi hphi m :=
  (Classical.choose_spec (OrdinaryNeumann.residual_uniform_bound B.dimension B.domain
    B.value (heatEpsilon_pos m) hT (baseProfile phi hphi))).1

def residualError {T : ℝ} (hT : 0 < T) {u : graph B.weight}
    (A : ActualSpectralLimit B hT u) {phi : Space k → ℝ}
    (U : UniformTraceData B A phi) (hphi : ContinuousOn phi (closure D))
    (m n : ℕ) : ℝ :=
  residualConstant B hT phi hphi m *
    (|A.tail.family.value (n + U.start) - B.value| +
      (A.tail.family.p (n + U.start) : ℝ)⁻¹)

theorem residualError_tendsto {T : ℝ} (hT : 0 < T)
    {u : graph B.weight} (A : ActualSpectralLimit B hT u)
    {phi : Space k → ℝ} (U : UniformTraceData B A phi)
    (hphi : ContinuousOn phi (closure D)) (m : ℕ) :
    Tendsto (residualError B hT A U hphi m) atTop (𝓝 0) := by
  have hv := A.data.value_tendsto.comp (tendsto_add_atTop_nat U.start)
  have hv0 : Tendsto (fun n =>
      |A.tail.family.value (n + U.start) - B.value|) atTop (𝓝 0) := by
    have hc : Tendsto (fun _ : ℕ => B.value) atTop (𝓝 B.value) :=
      tendsto_const_nhds
    simpa only [Function.comp_apply, sub_self, abs_zero] using (hv.sub hc).abs
  have hp0 : Tendsto (fun n =>
      (A.tail.family.p (n + U.start) : ℝ)⁻¹) atTop (𝓝 0) := by
    have hp := A.tail.family.p_tendsto.comp (tendsto_add_atTop_nat U.start)
    have hh := (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp hp
    exact hh.congr' (Eventually.of_forall fun n => by
      simp only [Function.comp_apply, one_div])
  change Tendsto (fun n => residualConstant B hT phi hphi m *
    (|A.tail.family.value (n + U.start) - B.value| +
      (A.tail.family.p (n + U.start) : ℝ)⁻¹)) atTop (𝓝 0)
  simpa only [add_zero, mul_zero] using
    (hv0.add hp0).const_mul (residualConstant B hT phi hphi m)

def comparisonRemainder {T : ℝ} (hT : 0 < T) {u : graph B.weight}
    (A : ActualSpectralLimit B hT u) {phi : Space k → ℝ}
    (U : UniformTraceData B A phi) (hphi : ContinuousOn phi (closure D))
    (m n : ℕ) : ℝ :=
  Real.exp ((B.value + 3) * T) *
    (traceError B A U n + shiftedGeometryError B A U hphi m n +
      residualError B hT A U hphi m n)

theorem comparisonRemainder_tendsto {T : ℝ} (hT : 0 < T)
    {u : graph B.weight} (A : ActualSpectralLimit B hT u)
    {phi : Space k → ℝ} (U : UniformTraceData B A phi)
    (hphi : ContinuousOn phi (closure D)) (m : ℕ) :
    Tendsto (comparisonRemainder B hT A U hphi m) atTop (𝓝 0) := by
  have hs := (traceError_tendsto B A U hphi).add
    (shiftedGeometryError_tendsto B hT A U hphi m)
  have hall := hs.add (residualError_tendsto B hT A U hphi m)
  change Tendsto (fun n => Real.exp ((B.value + 3) * T) *
    (traceError B A U n + shiftedGeometryError B A U hphi m n +
      residualError B hT A U hphi m n)) atTop (𝓝 0)
  simpa only [zero_add, add_zero, mul_zero] using
    hall.const_mul (Real.exp ((B.value + 3) * T))

theorem actual_regularized_comparison {T : ℝ} (hT : 0 < T)
    {u : graph B.weight} (A : ActualSpectralLimit B hT u)
    {phi : Space k → ℝ} (U : UniformTraceData B A phi)
    (hphi : ContinuousOn phi (closure D)) (m n : ℕ) :
    ∀ z ∈ fixedPullback B,
      |actualPullback B A U n z - regularizedPullback B A U hphi m n z| ≤
        heatShiftError B T phi hphi m + comparisonRemainder B hT A U hphi m n := by
  let j := n + U.start
  let p := A.tail.family.p j
  let hp : 0 < p := A.tail.family.p_pos j
  let lamp := A.tail.family.value j
  let eps : ℝ := heatEpsilon m
  let phiC : C(closure D, ℝ) := baseProfile phi hphi
  let delta := traceError B A U n +
    ‖baseHeat B (heatEpsilon m) (baseProfile phi hphi) - baseProfile phi hphi‖ +
      shiftedGeometryError B A U hphi m n
  let eta := residualError B hT A U hphi m n
  letI : NeZero p := ⟨hp.ne'⟩
  have htrace0 : 0 ≤ traceError B A U n :=
    (compact_uniformError_bounds B.domain.2.2.1.isCompact_closure
      B.domain.1.closure (U.profile n).outer_lipschitz.continuousOn hphi
      (fun x hx => le_compact_uniformError B.domain.2.2.1.isCompact_closure
        B.domain.1.closure (U.profile n).outer_lipschitz.continuousOn hphi hx)).1
  have hgeom0 : 0 ≤ shiftedGeometryError B A U hphi m n :=
    (compact_uniformError_bounds (fixedPullback_compact B)
      (fixedPullback_nonempty B)
      (regularizedPullback_continuousOn B hT A U hphi m n)
      (regularizedLimitPullback_continuousOn B hT.le phi hphi m)
      (fun z hz => le_compact_uniformError (fixedPullback_compact B)
        (fixedPullback_nonempty B)
        (regularizedPullback_continuousOn B hT A U hphi m n)
        (regularizedLimitPullback_continuousOn B hT.le phi hphi m) hz)).1
  have heta0 : 0 ≤ eta := by
    dsimp only [eta, residualError]
    exact mul_nonneg (residualConstant_nonneg B hT phi hphi m)
      (add_nonneg (abs_nonneg _)
        (inv_nonneg.mpr (Nat.cast_nonneg' _)))
  have hdelta0 : 0 ≤ delta := by
    dsimp only [delta]
    positivity
  have houter : ∀ᵐ y ∂rayParameterMeasure p D (A.tail.family.R j)
      (A.tail.family.W j).ennDensity,
      |(B.heatOuterTrace hT p hp (A.tail.large j)
          (A.data.eigenfunction j)) y -
        OrdinaryNeumann.lift B.dimension B.domain p B.value eps T phiC
          ((coordinates k p).symm
            (y.1, A.tail.family.R j y.1 • (y.2 : Space p)))| ≤ delta := by
    filter_upwards [(U.profile n).trace_eq_outer,
      rayParameter_ae_base B.domain.2.1 (A.tail.family.W j).ennDensity]
      with y hy hyD
    rw [hy]
    have hyc : y.1 ∈ closure D := subset_closure hyD
    have htr : |TraceProfile.outer (B := B) A (U.profile n) y.1 - phi y.1| ≤
        traceError B A U n :=
      le_compact_uniformError B.domain.2.2.1.isCompact_closure
        B.domain.1.closure (U.profile n).outer_lipschitz.continuousOn hphi hyc
    have hheat : |phi y.1 -
        baseHeat B (heatEpsilon m) (baseProfile phi hphi) ⟨y.1, hyc⟩| ≤
        ‖baseHeat B (heatEpsilon m) (baseProfile phi hphi) -
          baseProfile phi hphi‖ := by
      rw [← baseProfile_apply (D := D) phi hphi ⟨y.1, hyc⟩]
      simpa only [ContinuousMap.sub_apply, Real.norm_eq_abs, abs_sub_comm] using
        (baseHeat B (heatEpsilon m) (baseProfile phi hphi) -
          baseProfile phi hphi).norm_coe_le_norm ⟨y.1, hyc⟩
    have hgeom : |regularizedLimitPullback B T phi hphi m (y.1, 1) -
        regularizedPullback B A U hphi m n (y.1, 1)| ≤
        shiftedGeometryError B A U hphi m n := by
      rw [abs_sub_comm]
      exact le_compact_uniformError (fixedPullback_compact B)
        (fixedPullback_nonempty B)
        (regularizedPullback_continuousOn B hT A U hphi m n)
        (regularizedLimitPullback_continuousOn B hT.le phi hphi m)
        ⟨hyc, by norm_num⟩
    have hreglim : regularizedLimitPullback B T phi hphi m (y.1, 1) =
        baseHeat B (heatEpsilon m) (baseProfile phi hphi) ⟨y.1, hyc⟩ :=
      shiftedPullbackHeat_limit_outer B (heatEpsilon_pos m).le B.value
        (baseProfile phi hphi) hyc
    have hlift := lift_outer_direction B (eps := (heatEpsilon m : ℝ)) hT p hp
      (A.tail.large j) B.value phiC hyc y.2
    have hfixed := lift_fixedAssembly B hT (heatEpsilon_pos m) p hp
      (A.tail.large j) B.value phiC (z := (y.1, 1)) ⟨hyc, by norm_num⟩
    have hphysical : OrdinaryNeumann.lift B.dimension B.domain p B.value eps T phiC
          ((coordinates k p).symm
            (y.1, A.tail.family.R j y.1 • (y.2 : Space p))) =
        regularizedPullback B A U hphi m n (y.1, 1) := by
      change OrdinaryNeumann.lift B.dimension B.domain p B.value
          (heatEpsilon m : ℝ) T (baseProfile phi hphi)
          ((coordinates k p).symm
            (y.1, radius p T B.potential y.1 • (y.2 : Space p))) =
        shiftedPullbackHeat B B.value (heatEpsilon m : ℝ)
          (baseProfile phi hphi)
          (pullbackTime p T (radius p T B.potential)) (y.1, 1)
      exact hlift.trans hfixed
    rw [hphysical]
    have hsum := abs_sub_le (TraceProfile.outer (B := B) A (U.profile n) y.1)
      (phi y.1) (regularizedPullback B A U hphi m n (y.1, 1))
    have hsum2 := abs_sub_le (phi y.1)
      (baseHeat B (heatEpsilon m) (baseProfile phi hphi) ⟨y.1, hyc⟩)
      (regularizedPullback B A U hphi m n (y.1, 1))
    rw [hreglim] at hgeom
    dsimp only [delta]
    linarith
  have hres : ∀ z ∈ closure (Barrel.domain p D (A.tail.family.R j)),
      |(B.value - lamp) *
        OrdinaryNeumann.lift B.dimension B.domain p B.value eps T phiC z -
        OrdinaryNeumann.correction B.dimension B.domain p B.value eps T phiC z| ≤ eta := by
    intro z hz
    have hz' := hz
    change z ∈ closure (Barrel.domain p D (radius p T B.potential)) at hz'
    rw [Barrel.domain_closure p (radius_continuousOn p T B.continuous)
      (B.radius_positive hT p hp (A.tail.large j))] at hz'
    have hr : ‖fiberMap k p z‖ ≤ Real.sqrt (2 * T * p) :=
      hz'.2.trans (radius_le_scale p T (B.bounds _ hz'.1).1)
    have hrsq : ‖fiberMap k p z‖ ^ 2 ≤ 2 * T * p := by
      calc
        ‖fiberMap k p z‖ ^ 2 ≤ Real.sqrt (2 * T * p) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hr 2
        _ = 2 * T * p := Real.sq_sqrt (by positivity)
    have hb := (Classical.choose_spec
      (OrdinaryNeumann.residual_uniform_bound B.dimension B.domain B.value
        (heatEpsilon_pos m) hT (baseProfile phi hphi))).2 p hp lamp z hz'.1 hrsq
    change ‖(B.value - lamp) *
        OrdinaryNeumann.lift B.dimension B.domain p B.value
          (heatEpsilon m : ℝ) T (baseProfile phi hphi) z -
        OrdinaryNeumann.correction B.dimension B.domain p B.value
          (heatEpsilon m : ℝ) T (baseProfile phi hphi) z‖ ≤
      residualConstant B hT phi hphi m * (|lamp - B.value| + (p : ℝ)⁻¹) at hb
    simpa only [eta, residualError, j, p, lamp, eps, phiC,
      Real.norm_eq_abs] using hb
  have hlarge : 2 * (B.value + 3) ^ 2 * T / p ≤
      B.value + 3 - (B.value + 1) - 1 := by
    change 2 * (B.value + 3) ^ 2 * T /
      (A.tail.family.p (n + U.start) : ℝ) ≤
        B.value + 3 - (B.value + 1) - 1
    exact (U.barrier_scale n).trans_eq (by ring)
  have hb := eigen_regularized_heat_bound B hT p hp (A.tail.large j)
    (L := B.value + 1) (c := B.value + 3) (lamp := lamp)
    (lam := B.value) (eps := eps) (delta := delta) (eta := eta)
    (by linarith [B.value_pos]) (by linarith)
    (U.mixed_gap n) hlarge
    (U.spectral_bound n) (heatEpsilon_pos m) phiC
    (A.data.eigenfunction j) (A.data.eigen j)
    (U.profile n).full_lipschitz.continuous.continuousOn
    (U.profile n).full_rep hdelta0 heta0 houter hres
  intro z hz
  have hzphysical := fixedAssembly_mem_closure B hT p hp (A.tail.large j) hz
  have hzbound := hb (fixedAssembly B p hp T z) hzphysical
  have hfixed := lift_fixedAssembly B hT (heatEpsilon_pos m) p hp
    (A.tail.large j) B.value phiC hz
  change |(U.profile n).full (fixedAssembly B p hp T z) -
      OrdinaryNeumann.lift B.dimension B.domain p B.value eps T phiC
        (fixedAssembly B p hp T z)| ≤
      Real.exp ((B.value + 3) * T) * (delta + eta) at hzbound
  rw [show eps = (heatEpsilon m : ℝ) from rfl] at hzbound
  have hzbound' :
      |actualPullback B A U n z - regularizedPullback B A U hphi m n z| ≤
        Real.exp ((B.value + 3) * T) * (delta + eta) := by
    calc
      _ = |(U.profile n).full (fixedAssembly B p hp T z) -
          OrdinaryNeumann.lift B.dimension B.domain p B.value
            (heatEpsilon m : ℝ) T phiC (fixedAssembly B p hp T z)| := by
        congr 2
        exact hfixed.symm
      _ ≤ _ := hzbound
  change |actualPullback B A U n z - regularizedPullback B A U hphi m n z| ≤ _
  calc
    _ ≤ Real.exp ((B.value + 3) * T) * (delta + eta) := hzbound'
    _ = heatShiftError B T phi hphi m +
        comparisonRemainder B hT A U hphi m n := by
      dsimp only [delta, eta, heatShiftError, comparisonRemainder]
      ring


theorem base_frontier_nonempty (B : PolynomialBase D) : (frontier D).Nonempty := by
  letI : NeZero k := ⟨Nat.ne_of_gt B.dimension⟩
  apply nonempty_frontier_iff.mpr
  refine ⟨B.domain.1, ?_⟩
  intro heq
  have h : Bornology.IsBounded (Set.univ : Set (Space k)) :=
    heq ▸ B.domain.2.2.1
  exact NormedSpace.unbounded_univ ℝ (Space k) h

theorem traceError_nonneg {T : ℝ} {hT : 0 < T} {u : graph B.weight}
    (A : ActualSpectralLimit B hT u) {phi : Space k → ℝ}
    (U : UniformTraceData B A phi) (hphi : ContinuousOn phi (closure D))
    (n : ℕ) : 0 ≤ traceError B A U n :=
  (compact_uniformError_bounds B.domain.2.2.1.isCompact_closure
    B.domain.1.closure (U.profile n).outer_lipschitz.continuousOn hphi
    (fun x hx => le_compact_uniformError B.domain.2.2.1.isCompact_closure
      B.domain.1.closure (U.profile n).outer_lipschitz.continuousOn hphi hx)).1

theorem shiftedGeometryError_nonneg {T : ℝ} (hT : 0 < T)
    {u : graph B.weight} (A : ActualSpectralLimit B hT u)
    {phi : Space k → ℝ} (U : UniformTraceData B A phi)
    (hphi : ContinuousOn phi (closure D)) (m n : ℕ) :
    0 ≤ shiftedGeometryError B A U hphi m n :=
  (compact_uniformError_bounds (fixedPullback_compact B)
    (fixedPullback_nonempty B)
    (regularizedPullback_continuousOn B hT A U hphi m n)
    (regularizedLimitPullback_continuousOn B hT.le phi hphi m)
    (fun z hz => le_compact_uniformError (fixedPullback_compact B)
      (fixedPullback_nonempty B)
      (regularizedPullback_continuousOn B hT A U hphi m n)
      (regularizedLimitPullback_continuousOn B hT.le phi hphi m) hz)).1

theorem pullbackGeometryError_nonneg {T : ℝ} (hT : 0 < T)
    {u : graph B.weight} (A : ActualSpectralLimit B hT u)
    {phi : Space k → ℝ} (U : UniformTraceData B A phi)
    (hphi : ContinuousOn phi (closure D)) (n : ℕ) :
    0 ≤ pullbackGeometryError B A U hphi n :=
  (compact_uniformError_bounds (fixedPullback_compact B)
    (fixedPullback_nonempty B)
    (unregularizedPullback_continuousOn B hT A U hphi n)
    (limitPullback_continuousOn B hT.le phi hphi)
    (fun z hz => le_compact_uniformError (fixedPullback_compact B)
      (fixedPullback_nonempty B)
      (unregularizedPullback_continuousOn B hT A U hphi n)
      (limitPullback_continuousOn B hT.le phi hphi) hz)).1

def actualHeatLiftData {T : ℝ} (hT : 0 < T)
    {u : graph B.weight} (A : ActualSpectralLimit B hT u)
    {phi : Space k → ℝ} (U : UniformTraceData B A phi)
    (hphi : ContinuousOn phi (closure D)) :
    HeatLiftComparisonData (Space k × ℝ) (Space k) (Space k × ℝ) where
  fullSet := fixedPullback B
  outerSet := closure D
  verticalSet := frontier D ×ˢ Icc 0 1
  full_compact := fixedPullback_compact B
  outer_compact := B.domain.2.2.1.isCompact_closure
  vertical_compact := (DomainBasics.frontier_compact B.domain).prod isCompact_Icc
  full_nonempty := fixedPullback_nonempty B
  outer_nonempty := B.domain.1.closure
  vertical_nonempty := (base_frontier_nonempty B).prod ⟨0, by norm_num⟩
  outerMap := fun x => (x, 1)
  verticalMap := id
  outerMap_continuous := by fun_prop
  verticalMap_continuous := continuousOn_id
  outerMap_maps := by intro x hx; exact ⟨hx, by norm_num⟩
  verticalMap_maps := by
    intro z hz
    exact ⟨frontier_subset_closure hz.1, hz.2⟩
  actual := actualPullback B A U
  regularized := regularizedPullback B A U hphi
  heatLift := unregularizedPullback B A U hphi
  limitLift := limitPullback B T phi hphi
  outerLimit := phi
  verticalLimit := limitPullback B T phi hphi
  actual_continuous := actualPullback_continuousOn B A U
  regularized_continuous := regularizedPullback_continuousOn B hT A U hphi
  heatLift_continuous := unregularizedPullback_continuousOn B hT A U hphi
  limitLift_continuous := limitPullback_continuousOn B hT.le phi hphi
  outerLimit_continuous := hphi
  verticalLimit_continuous :=
    (limitPullback_continuousOn B hT.le phi hphi).mono (by
      intro z hz
      exact ⟨frontier_subset_closure hz.1, hz.2⟩)
  outer_limit_identity := by
    intro x hx
    exact pullbackHeat_limit_outer B B.value (baseProfile phi hphi) hx
  vertical_limit_identity := by intros; rfl
  shiftError := heatShiftError B T phi hphi
  comparisonRemainder := comparisonRemainder B hT A U hphi
  geometryError := pullbackGeometryError B A U hphi
  shift_nonnegative := by
    intro m
    dsimp only [heatShiftError]
    positivity
  remainder_nonnegative := by
    intro m n
    dsimp only [comparisonRemainder]
    exact mul_nonneg (Real.exp_pos _).le
      (add_nonneg
        (add_nonneg (traceError_nonneg B A U hphi n)
          (shiftedGeometryError_nonneg B hT A U hphi m n))
        (mul_nonneg (residualConstant_nonneg B hT phi hphi m)
          (add_nonneg (abs_nonneg _) (inv_nonneg.mpr (Nat.cast_nonneg' _)))))
  geometry_nonnegative := pullbackGeometryError_nonneg B hT A U hphi
  shift_tendsto := heatShiftError_tendsto B phi hphi
  remainder_tendsto := comparisonRemainder_tendsto B hT A U hphi
  geometry_tendsto := pullbackGeometryError_tendsto B hT A U hphi
  comparison_bound := actual_regularized_comparison B hT A U hphi
  remove_shift_bound := by
    intro m n z hz
    exact shiftedPullbackHeat_remove_shift B hT.le B.value_pos.le
      (by linarith : B.value ≤ B.value + 3) (heatEpsilon_pos m).le
      (baseProfile phi hphi)
      (fun z hz => ⟨pullbackTime_nonneg B hT _ (A.tail.family.p_pos _)
        (A.tail.large _) hz, pullbackTime_le B hT.le _ z⟩) z hz
  pullback_time_bound := by
    intro n z hz
    exact le_compact_uniformError (fixedPullback_compact B)
      (fixedPullback_nonempty B)
      (unregularizedPullback_continuousOn B hT A U hphi n)
      (limitPullback_continuousOn B hT.le phi hphi) hz

theorem actual_uniform_heat_lift {T : ℝ} (hT : 0 < T)
    (hsep : 2 * T * B.value < 1)
    (u : graph B.weight) (hu : IsFormEigenfunction B.weight B.value u)
    (hn : ‖scalarMap B.weight u‖ = 1)
    (hsimple : Module.finrank ℝ
      (Variational.formEigenspace (scalarMap B.weight) B.value) = 1)
    (phi : Space k → ℝ) (hphi : ContinuousOn phi (closure D))
    (hrep : scalarMap B.weight u =ᵐ[B.weight.measure] phi) :
    ∃ (A : ActualSpectralLimit B hT u) (U : UniformTraceData B A phi),
      let H := actualHeatLiftData B hT A U hphi
      Tendsto H.liftError atTop (𝓝 0) ∧
        Tendsto H.totalError atTop (𝓝 0) ∧
        Tendsto H.fullMaximum atTop (𝓝 H.fullLimitMaximum) ∧
        Tendsto H.outerMaximum atTop (𝓝 H.outerLimitMaximum) ∧
        Tendsto H.verticalMaximum atTop (𝓝 H.verticalLimitMaximum) ∧
        Tendsto H.boundaryMaximum atTop (𝓝 H.boundaryLimitMaximum) ∧
        (∀ᶠ n in atTop, 0 < H.boundaryMaximum n) ∧
        Tendsto H.ratio atTop (𝓝 H.limitRatio) := by
  let A := Classical.choice (actual_barrel_spectral B hT hsep u hu hn hsimple)
  let U := Classical.choice (exists_uniformTraceData B A phi hphi hrep)
  refine ⟨A, U, ?_⟩
  have hraw : Weighted.IsEigenfunction B.weight B.value phi :=
    (WeightedSobolev.isEigenfunction_iff B.weight).2 ⟨u, hu, hrep⟩
  obtain ⟨x, hx, hpos⟩ :=
    (hraw.exists_pos_neg B.domain.2.1.measurableSet B.value_pos.ne').1
  exact (actualHeatLiftData B hT A U hphi).detailed_heat_lift
    ⟨x, subset_closure hx, hpos⟩


theorem angularIntegral_eq_of_base_norm {p : ℕ}
    (f : Space (k + p) → ℝ) {z w : Space (k + p)}
    (hb : baseMap k p z = baseMap k p w)
    (hn : ‖fiberMap k p z‖ = ‖fiberMap k p w‖) :
    angularIntegral f z = angularIntegral f w := by
  unfold angularIntegral
  apply integral_congr_ae
  exact Eventually.of_forall fun omega => congrArg f (by
    apply (coordinates k p).injective
    rw [sphericalSample_coordinates, sphericalSample_coordinates, hb, hn])

theorem actualPullback_image_full {T : ℝ} (hT : 0 < T)
    {u : graph B.weight} (A : ActualSpectralLimit B hT u)
    {phi : Space k → ℝ} (U : UniformTraceData B A phi) (n : ℕ) :
    (U.profile n).full '' closure (Barrel.domain
        (A.tail.family.p (n + U.start)) D
        (A.tail.family.R (n + U.start))) =
      actualPullback B A U n '' fixedPullback B := by
  let j := n + U.start
  let p := A.tail.family.p j
  let hp : 0 < p := A.tail.family.p_pos j
  ext a
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hz' := hz
    change z ∈ closure (Barrel.domain p D (radius p T B.potential)) at hz'
    rw [Barrel.domain_closure p (radius_continuousOn p T B.continuous)
      (B.radius_positive hT p hp (A.tail.large j))] at hz'
    let x := baseMap k p z
    let R := radius p T B.potential x
    have hR : 0 < R := B.radius_positive hT p hp (A.tail.large j) x hz'.1
    let s := ‖fiberMap k p z‖ / R
    have hs0 : 0 ≤ s := div_nonneg (norm_nonneg _) hR.le
    have hs1 : s ≤ 1 := (div_le_one hR).mpr hz'.2
    let q : Space k × ℝ := (x, s)
    have hq : q ∈ fixedPullback B := ⟨hz'.1, hs0, hs1⟩
    refine ⟨q, hq, ?_⟩
    have hw := fixedAssembly_mem_closure B hT p hp (A.tail.large j) hq
    have hb : baseMap k p z = baseMap k p (fixedAssembly B p hp T q) := by
      rw [fixedAssembly_base]
    have hn : ‖fiberMap k p z‖ =
        ‖fiberMap k p (fixedAssembly B p hp T q)‖ := by
      rw [fixedAssembly_fiber, norm_smul, fiberAxis_norm, mul_one,
        Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hR.le hs0)]
      change ‖fiberMap k p z‖ = R * s
      dsimp only [s]
      rw [mul_div_cancel₀ _ hR.ne']
    change actualPullback B A U n q = (U.profile n).full z
    dsimp only [actualPullback]
    rw [← (U.profile n).radial_pointwise z hz,
      ← (U.profile n).radial_pointwise (fixedAssembly B p hp T q) hw]
    exact angularIntegral_eq_of_base_norm (U.profile n).full hb.symm hn.symm
  · rintro ⟨q, hq, rfl⟩
    refine ⟨fixedAssembly B p hp T q,
      fixedAssembly_mem_closure B hT p hp (A.tail.large j) hq, ?_⟩
    rfl

theorem actualPullback_image_frontier {T : ℝ} (hT : 0 < T)
    {u : graph B.weight} (A : ActualSpectralLimit B hT u)
    {phi : Space k → ℝ} (U : UniformTraceData B A phi) (n : ℕ) :
    (U.profile n).full '' frontier (Barrel.domain
        (A.tail.family.p (n + U.start)) D
        (A.tail.family.R (n + U.start))) =
      ((fun x => actualPullback B A U n (x, 1)) '' closure D) ∪
        (actualPullback B A U n '' (frontier D ×ˢ Icc 0 1)) := by
  let j := n + U.start
  let p := A.tail.family.p j
  let hp : 0 < p := A.tail.family.p_pos j
  ext a
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hzcl : z ∈ closure (Barrel.domain p D (radius p T B.potential)) := by
      exact frontier_subset_closure hz
    have hzgeom := hzcl
    rw [Barrel.domain_closure p (radius_continuousOn p T B.continuous)
      (B.radius_positive hT p hp (A.tail.large j))] at hzgeom
    let x := baseMap k p z
    let R := radius p T B.potential x
    have hR : 0 < R := B.radius_positive hT p hp (A.tail.large j) x hzgeom.1
    let s := ‖fiberMap k p z‖ / R
    have hs0 : 0 ≤ s := div_nonneg (norm_nonneg _) hR.le
    have hs1 : s ≤ 1 := (div_le_one hR).mpr hzgeom.2
    let q : Space k × ℝ := (x, s)
    have hq : q ∈ fixedPullback B := ⟨hzgeom.1, hs0, hs1⟩
    have hw := fixedAssembly_mem_closure B hT p hp (A.tail.large j) hq
    have hb : baseMap k p z = baseMap k p (fixedAssembly B p hp T q) := by
      rw [fixedAssembly_base]
    have hn : ‖fiberMap k p z‖ =
        ‖fiberMap k p (fixedAssembly B p hp T q)‖ := by
      rw [fixedAssembly_fiber, norm_smul, fiberAxis_norm, mul_one,
        Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hR.le hs0)]
      change ‖fiberMap k p z‖ = R * s
      dsimp only [s]
      rw [mul_div_cancel₀ _ hR.ne']
    have hvalue : actualPullback B A U n q = (U.profile n).full z := by
      dsimp only [actualPullback]
      rw [← (U.profile n).radial_pointwise z hzcl,
        ← (U.profile n).radial_pointwise (fixedAssembly B p hp T q) hw]
      exact angularIntegral_eq_of_base_norm (U.profile n).full hb.symm hn.symm
    have hzfront := hz
    change z ∈ frontier (Barrel.domain p D (radius p T B.potential)) at hzfront
    rw [Barrel.domain_frontier (p := p) (D := D)
      (R := radius p T B.potential) B.domain.2.1
      (radius_continuousOn p T B.continuous)
      (B.radius_positive hT p hp (A.tail.large j))] at hzfront
    rcases hzfront with hout | hvert
    · left
      refine ⟨x, hzgeom.1, ?_⟩
      have hout' : ‖fiberMap k p z‖ =
          radius p T B.potential (baseMap k p z) := by
        simpa only [baseMap_apply, fiberMap_apply] using hout.2
      have hs : s = 1 := by
        dsimp only [s, R, x]
        rw [hout', div_self hR.ne']
      simpa only [q, hs] using hvalue
    · right
      refine ⟨q, ⟨hvert.1, hs0, hs1⟩, hvalue⟩
  · rintro (hout | hvert)
    · rcases hout with ⟨x, hx, rfl⟩
      let q : Space k × ℝ := (x, 1)
      refine ⟨fixedAssembly B p hp T q, ?_, rfl⟩
      change fixedAssembly B p hp T q ∈
        frontier (Barrel.domain p D (radius p T B.potential))
      rw [Barrel.domain_frontier (p := p) (D := D)
        (R := radius p T B.potential) B.domain.2.1
        (radius_continuousOn p T B.continuous)
        (B.radius_positive hT p hp (A.tail.large j))]
      left
      change baseMap k p (fixedAssembly B p hp T q) ∈ closure D ∧
        ‖fiberMap k p (fixedAssembly B p hp T q)‖ =
          radius p T B.potential (baseMap k p (fixedAssembly B p hp T q))
      rw [fixedAssembly_base, fixedAssembly_fiber]
      constructor
      · exact hx
      · simp only [q, Prod.fst, Prod.snd, mul_one, norm_smul,
          fiberAxis_norm, mul_one, Real.norm_eq_abs,
          abs_of_pos (B.radius_positive hT p hp (A.tail.large j) x hx)]
    · rcases hvert with ⟨q, hq, rfl⟩
      refine ⟨fixedAssembly B p hp T q, ?_, rfl⟩
      change fixedAssembly B p hp T q ∈
        frontier (Barrel.domain p D (radius p T B.potential))
      rw [Barrel.domain_frontier (p := p) (D := D)
        (R := radius p T B.potential) B.domain.2.1
        (radius_continuousOn p T B.continuous)
        (B.radius_positive hT p hp (A.tail.large j))]
      right
      change baseMap k p (fixedAssembly B p hp T q) ∈ frontier D ∧
        ‖fiberMap k p (fixedAssembly B p hp T q)‖ ≤
          radius p T B.potential (baseMap k p (fixedAssembly B p hp T q))
      rw [fixedAssembly_base, fixedAssembly_fiber]
      constructor
      · exact hq.1
      · rw [norm_smul, fiberAxis_norm, mul_one, Real.norm_eq_abs,
          abs_of_nonneg (mul_nonneg
            (B.radius_positive hT p hp (A.tail.large j) q.1
              (frontier_subset_closure hq.1)).le hq.2.1)]
        exact mul_le_of_le_one_right
          (B.radius_positive hT p hp (A.tail.large j) q.1
            (frontier_subset_closure hq.1)).le hq.2.2

theorem actual_maxima_identification {T : ℝ} (hT : 0 < T)
    {u : graph B.weight} (A : ActualSpectralLimit B hT u)
    {phi : Space k → ℝ} (U : UniformTraceData B A phi)
    (hphi : ContinuousOn phi (closure D)) (n : ℕ) :
    let H := actualHeatLiftData B hT A U hphi
    sSup ((U.profile n).full '' closure (Barrel.domain
        (A.tail.family.p (n + U.start)) D
        (A.tail.family.R (n + U.start)))) = H.fullMaximum n ∧
      sSup ((U.profile n).full '' frontier (Barrel.domain
        (A.tail.family.p (n + U.start)) D
        (A.tail.family.R (n + U.start)))) = H.boundaryMaximum n := by
  let H := actualHeatLiftData B hT A U hphi
  constructor
  · change sSup ((U.profile n).full '' closure (Barrel.domain
      (A.tail.family.p (n + U.start)) D
      (A.tail.family.R (n + U.start)))) =
      sSup (actualPullback B A U n '' fixedPullback B)
    exact congrArg sSup (actualPullback_image_full B hT A U n)
  · let Souter := (fun x => actualPullback B A U n (x, 1)) '' closure D
    let Svertical := actualPullback B A U n '' (frontier D ×ˢ Icc 0 1)
    have houterCompact : IsCompact Souter :=
      H.outer_compact.image_of_continuousOn
        ((H.actual_continuous n).comp H.outerMap_continuous H.outerMap_maps)
    have hverticalCompact : IsCompact Svertical :=
      H.vertical_compact.image_of_continuousOn
        ((H.actual_continuous n).comp H.verticalMap_continuous H.verticalMap_maps)
    have houterNonempty : Souter.Nonempty := H.outer_nonempty.image _
    have hverticalNonempty : Svertical.Nonempty := H.vertical_nonempty.image _
    change sSup ((U.profile n).full '' frontier (Barrel.domain
      (A.tail.family.p (n + U.start)) D
      (A.tail.family.R (n + U.start)))) = max (sSup Souter) (sSup Svertical)
    rw [actualPullback_image_frontier B hT A U n]
    exact csSup_union houterCompact.bddAbove houterNonempty
      hverticalCompact.bddAbove hverticalNonempty


end Heat

end HotSpots.Barrel.PolynomialBase
