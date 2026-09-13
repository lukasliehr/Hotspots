import HotSpots.Foundations.WingActualOrientedLimit
import HotSpots.Foundations.ActualNeumannGradient
import HotSpots.Foundations.OddEigenfunctionNormalization
import HotSpots.Foundations.WingSupAbsorption
import HotSpots.Foundations.RelativeLipschitzCoreBound
import HotSpots.Foundations.FilterLipschitzL2Uniform
import HotSpots.Foundations.CompactLipschitzFamily
import HotSpots.Foundations.ExtremaLimits

/-! Pointwise representatives for the actual finite-wing eigenfunctions.
This is the first composition step in `cor:core-wing-pointwise-discharge`. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open MeasureTheory Set Filter Metric
open scoped NNReal Topology BoundedContinuousFunction

namespace HotSpots.Wing
open Cylinder WeightedSobolev

variable {n : ℕ} {c m : ℝ} (hc : 0 ≤ c) (hm : 0 < m)
  (hM : ∀ y : Space n, ‖y‖ ≤ 3 * Real.sqrt n → 4 * excessSum c y ≤ m ^ 2)
  (hn : 0 < n) {E : Space (n + 1) → ℝ} {K : ℝ≥0} (hE : LipschitzWith K E)

private theorem maxOn_congr_on {d : ℕ} {S : Set (Space d)}
    {f g : Space d → ℝ} (h : EqOn f g S) : maxOn S f = maxOn S g := by
  unfold maxOn
  congr 1
  ext y
  simp only [mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, (h hx).symm⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, h hx⟩

/-- Every actual positive-eigenvalue wing eigenpair has its unique continuous
closure representative with the sharp relative Lipschitz coefficient. -/
theorem actual_wing_eigen_representative
    (hV : ConvexOn ℝ univ E) {ell lam : ℝ} (hell : 0 < ell) (hlam : 0 < lam)
    (F : graph (weight hc hm hM hn hE ell))
    (hF : IsFormEigenfunction (weight hc hm hM hn hE ell) lam F) :
    let M := (eLpNorm
      (scalarMap (weight hc hm hM hn hE ell) F)
      (⊤ : ENNReal) (weight hc hm hM hn hE ell).measure).toReal
    ∃ f : Space (n + 1) → ℝ,
      LipschitzOnWith
        ⟨Real.sqrt (Real.exp 1 * lam) * M, by positivity⟩ f
        (closure (domain n m)) ∧
      scalarMap (weight hc hm hM hn hE ell) F
        =ᵐ[(weight hc hm hM hn hE ell).measure] f ∧
      (∀ z ∈ closure (domain n m), |f z| ≤ M) ∧
      maxOn (closure (domain n m)) (fun z => |f z|) = M := by
  dsimp only
  let W := weight hc hm hM hn hE ell
  let M := (eLpNorm (scalarMap W F) (⊤ : ENNReal) W.measure).toReal
  obtain ⟨J, hJ⟩ := potential_lipschitzOn hc hm hM hE ell
  have hsub : domain n m ⊆ neighborhood n m :=
    subset_closure.trans (closure_domain_subset_neighborhood hn m)
  have hUL : LipschitzOnWith J (potential E c m ell) (domain n m) := hJ.mono hsub
  have hUc : ConvexOn ℝ (domain n m) (potential E c m ell) := by
    have hp := potential_convex hc hm hM hV hell.le
    refine ⟨Cylinder.slab_convex (convex_ball 0 _), ?_⟩
    intro x hx y hy a b ha hb hab
    exact hp.2 (hsub hx) (hsub hy) ha hb hab
  have hdensity : (fun z => (W.density z : ℝ)) =ᵐ[volume.restrict (domain n m)]
      (fun z => Real.exp (-potential E c m ell z)) := by
    filter_upwards [weight_density hc hm hM hn hE ell] with z hz
    change (W.density z : ℝ) = Real.exp (-potential E c m ell z)
    rw [show (W.density z : ℝ) = Wing.density E c m ell z by simpa only [W] using hz]
    rfl
  obtain ⟨f, hfLip, hfBound, hrep⟩ :=
    (actual_neumann_eigen_gradient W (Nat.succ_pos n) (domain_open n m)
      (domain_bounded n m) (Cylinder.slab_convex (convex_ball 0 _))
      (domain_nonempty hn hm) hUL hUc hdensity hlam hF).1
  have hbase : MemLp (scalarMap W F) 2 (volume.restrict (domain n m)) :=
    W.memLp_iff.mp (Lp.memLp (scalarMap W F))
  have hmax := (continuous_closure_essential_norm_raw W (domain_open n m)
    (domain_bounded n m) (domain_nonempty hn hm) hbase hfLip.continuousOn
    (W.ae_iff.mp hrep)).2
  refine ⟨f, ?_, hrep, ?_, ?_⟩
  · simpa only [W, M] using hfLip
  · intro z hz
    simpa only [W, M, Real.norm_eq_abs] using hfBound z hz
  · simpa only [W, M, Real.norm_eq_abs] using hmax

/-- Simultaneously choose the canonical continuous representatives of an
actual first-wing eigenfamily.  Only positive stiffness is used later. -/
theorem exists_actual_wing_representative_family
    (hV : ConvexOn ℝ univ E)
    (F : ∀ ell : ℝ, graph (weight hc hm hM hn hE ell))
    (hF : ∀ ell, IsFormEigenfunction (weight hc hm hM hn hE ell)
      (firstValue hc hm hM hn hE ell) (F ell)) :
    ∃ f : ℝ → Space (n + 1) → ℝ, ∀ ell : ℝ, 0 < ell →
      let M := (eLpNorm
        (scalarMap (weight hc hm hM hn hE ell) (F ell))
        (⊤ : ENNReal) (weight hc hm hM hn hE ell).measure).toReal
      LipschitzOnWith
          ⟨Real.sqrt (Real.exp 1 * firstValue hc hm hM hn hE ell) * M,
            by positivity⟩
          (f ell) (closure (domain n m)) ∧
        scalarMap (weight hc hm hM hn hE ell) (F ell)
          =ᵐ[(weight hc hm hM hn hE ell).measure] f ell ∧
        (∀ z ∈ closure (domain n m), |f ell z| ≤ M) ∧
        maxOn (closure (domain n m)) (fun z => |f ell z|) = M := by
  choose f hf using fun ell : {ell : ℝ // 0 < ell} =>
    actual_wing_eigen_representative hc hm hM hn hE hV ell.2
      (firstValue_pos hc hm hM hn hE ell.1) (F ell.1) (hF ell.1)
  refine ⟨fun ell => if h : 0 < ell then f ⟨ell, h⟩ else 0, ?_⟩
  intro ell hell
  simpa only [dif_pos hell] using hf ⟨ell, hell⟩

/-- The gradient estimate and the proved wing barrier give the required
absorption of the full maximum into the fixed core maximum. -/
theorem oriented_family_max_absorption
    (he : ∀ z, E (reflection n z) = E z)
    (hV : ConvexOn ℝ univ E)
    {V : Weight (CorePotential.core n)} {u : graph V}
    (F : ∀ ell : ℝ, graph (weight hc hm hM hn hE ell))
    (hO : OrientedLimit hc hm hM hn hE he V u F) :
    ∃ f : ℝ → Space (n + 1) → ℝ, ∃ e : ℝ → ℝ,
      Tendsto e atTop (𝓝 0) ∧
      (∀ ell : ℝ, 0 < ell →
        let M := (eLpNorm
          (scalarMap (weight hc hm hM hn hE ell) (F ell))
          (⊤ : ENNReal) (weight hc hm hM hn hE ell).measure).toReal
        LipschitzOnWith
            ⟨Real.sqrt (Real.exp 1 * firstValue hc hm hM hn hE ell) * M,
              by positivity⟩ (f ell) (closure (domain n m)) ∧
        ContinuousOn (f ell) (closure (domain n m)) ∧
        scalarMap (weight hc hm hM hn hE ell) (F ell)
          =ᵐ[(weight hc hm hM hn hE ell).measure] f ell ∧
        maxOn (closure (domain n m)) (fun z => |f ell z|) = M) ∧
      (∀ᶠ ell : ℝ in atTop,
        maxOn (closure (domain n m)) (fun z => |f ell z|) ≤
          (1 + e ell) *
            maxOn (closure (CorePotential.core n)) (fun z => |f ell z|)) := by
  obtain ⟨f, hf⟩ := exists_actual_wing_representative_family
    hc hm hM hn hE hV F hO.eigen
  obtain ⟨L, hL, hlamL⟩ := hO.eigenvalues_bounded
  let CL : ℝ := Real.sqrt (Real.exp 1 * L)
  have hCL : 0 ≤ CL := Real.sqrt_nonneg _
  have hLip : ∀ ell : ℝ, 0 < ell → firstValue hc hm hM hn hE ell ≤ L → LipschitzOnWith
      ((CL * maxOn (closure (domain n m)) (fun z => |f ell z|)).toNNReal)
      (f ell) (closure (domain n m)) := by
    intro ell hell hval
    let M : ℝ := (eLpNorm
      (scalarMap (weight hc hm hM hn hE ell) (F ell))
      (⊤ : ENNReal) (weight hc hm hM hn hE ell).measure).toReal
    have hM0 : 0 ≤ M := ENNReal.toReal_nonneg
    have hsqrt : Real.sqrt (Real.exp 1 * firstValue hc hm hM hn hE ell) ≤ CL := by
      apply Real.sqrt_le_sqrt
      exact mul_le_mul_of_nonneg_left hval (Real.exp_pos 1).le
    have hcoef :
        (⟨Real.sqrt (Real.exp 1 * firstValue hc hm hM hn hE ell) * M,
          by positivity⟩ : ℝ≥0) ≤
        (CL * maxOn (closure (domain n m)) (fun z => |f ell z|)).toNNReal := by
      rw [(hf ell hell).2.2.2]
      apply (NNReal.coe_le_coe).mp
      change Real.sqrt (Real.exp 1 * firstValue hc hm hM hn hE ell) * M ≤
        ((CL * M).toNNReal : ℝ)
      rw [Real.coe_toNNReal _ (mul_nonneg hCL hM0)]
      exact mul_le_mul_of_nonneg_right hsqrt hM0
    exact (hf ell hell).1.weaken hcoef
  obtain ⟨e, he0, heAbs⟩ := wing_bound_explicit hc hm hM hn hE he
    L CL hL hCL F (firstValue hc hm hM hn hE) f
    (fun ell _ => hO.eigen ell)
    (fun ell _ => (firstValue_pos hc hm hM hn hE ell).le)
    hlamL (fun ell hell => (hf ell hell).1.continuousOn)
    (fun ell hell => (hf ell hell).2.1) hLip
  exact ⟨f, e, he0, fun ell hell =>
    ⟨(hf ell hell).1, (hf ell hell).1.continuousOn,
      (hf ell hell).2.1, (hf ell hell).2.2.2⟩,
    heAbs⟩

/-- Probability normalization, fixed-core `L²` convergence and absorption
give common full-cylinder supremum and Lipschitz bounds. -/
theorem oriented_family_uniform_bounds
    (he : ∀ z, E (reflection n z) = E z)
    (hV : ConvexOn ℝ univ E)
    {V : Weight (CorePotential.core n)} {u : graph V}
    (F : ∀ ell : ℝ, graph (weight hc hm hM hn hE ell))
    (hO : OrientedLimit hc hm hM hn hE he V u F) :
    ∃ f : ℝ → Space (n + 1) → ℝ, ∃ e : ℝ → ℝ, ∃ S L : ℝ,
      Tendsto e atTop (𝓝 0) ∧ 0 ≤ S ∧ 0 ≤ L ∧
      (∀ᶠ ell : ℝ in atTop,
        let M := (eLpNorm
          (scalarMap (weight hc hm hM hn hE ell) (F ell))
          (⊤ : ENNReal) (weight hc hm hM hn hE ell).measure).toReal
        M ≤ S ∧
        LipschitzOnWith L.toNNReal (f ell) (closure (domain n m)) ∧
        scalarMap (weight hc hm hM hn hE ell) (F ell)
          =ᵐ[(weight hc hm hM hn hE ell).measure] f ell ∧
        maxOn (closure (domain n m)) (fun z => |f ell z|) = M) ∧
      (∀ᶠ ell : ℝ in atTop,
        maxOn (closure (domain n m)) (fun z => |f ell z|) ≤
          (1 + e ell) *
            maxOn (closure (CorePotential.core n)) (fun z => |f ell z|)) := by
  obtain ⟨f, e, he0, hf, habsorb⟩ :=
    oriented_family_max_absorption hc hm hM hn hE he hV F hO
  obtain ⟨L0, hL0, hvalues⟩ := hO.eigenvalues_bounded
  let CL : ℝ := Real.sqrt (Real.exp 1 * L0)
  have hCL : 0 ≤ CL := Real.sqrt_nonneg _
  obtain ⟨a, haK, r, R, hr, hrR, hinner, houter⟩ :=
    ConvexDomain.exists_inner_outer_balls (K := CorePotential.core n)
      (slab_open isOpen_ball)
      (Cylinder.slab_bounded isBounded_ball)
      (slab_nonempty (by norm_num : (-4 : ℝ) < 4)
        (nonempty_ball.mpr (CoreMarginal.radius_pos hn)))
  let Q : ℝ := max 1 (‖scalarMap V u‖ + 1)
  have hQ : 0 ≤ Q := by dsimp only [Q]; positivity
  have hnorms : ∀ᶠ ell : ℝ in atTop,
      ‖scalarMap V (coreRestriction hc hm hM hn hE V ell (F ell))‖ ≤ Q :=
    ((tendsto_norm.comp hO.core).eventually
      (Iio_mem_nhds (by linarith : ‖scalarMap V u‖ < ‖scalarMap V u‖ + 1))).mono
      fun _ h => h.le.trans (le_max_right _ _)
  let rho : ℝ := min (R + r) (1 / (4 * (CL + 1)))
  let kappa : ℝ := (V.lower : ℝ) * ConvexDomain.localVolumeConstant (n + 1) r R * rho ^ (n + 1)
  have hrho : 0 < rho := by
    dsimp only [rho]
    exact lt_min (by linarith) (one_div_pos.mpr (by positivity))
  have hkappa : 0 < kappa := by
    dsimp only [kappa]
    exact mul_pos (mul_pos V.lower_pos (ConvexDomain.localVolumeConstant_pos hr hrR))
      (pow_pos hrho _)
  let S : ℝ := 4 * Q / Real.sqrt kappa
  have hS : 0 ≤ S := by dsimp only [S]; positivity
  let L : ℝ := CL * S
  have hL : 0 ≤ L := mul_nonneg hCL hS
  have heSmall : ∀ᶠ ell : ℝ in atTop, 1 + e ell ≤ 2 :=
    (he0.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1))).mono fun _ h => by linarith
  refine ⟨f, e, S, L, he0, hS, hL, ?_, habsorb⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ), hvalues, hnorms, habsorb,
    heSmall] with ell hell hval hnorm habs hsmall
  let M : ℝ := (eLpNorm
    (scalarMap (weight hc hm hM hn hE ell) (F ell))
    (⊤ : ENNReal) (weight hc hm hM hn hE ell).measure).toReal
  let Mc : ℝ := maxOn (closure (CorePotential.core n)) (fun z => |f ell z|)
  have hM0 : 0 ≤ M := ENNReal.toReal_nonneg
  have hcont := (hf ell hell).2.1
  have hcontC : ContinuousOn (f ell) (closure (CorePotential.core n)) :=
    hcont.mono (closure_mono (core_subset_domain hm))
  have hcoreNonempty : (closure (CorePotential.core n)).Nonempty :=
    (slab_nonempty (by norm_num : (-4 : ℝ) < 4)
      (nonempty_ball.mpr (CoreMarginal.radius_pos hn))).mono subset_closure
  have hMc : 0 ≤ Mc := by
    obtain ⟨z, hz⟩ := hcoreNonempty
    have hzle := (StatementAudit.maxOn_isLUB
      (Cylinder.slab_bounded isBounded_ball).isCompact_closure
      ⟨z, hz⟩ hcontC.abs).1 ⟨z, hz, rfl⟩
    exact (abs_nonneg (f ell z)).trans hzle
  have habs2 : M ≤ 2 * Mc := by
    rw [(hf ell hell).2.2.2] at habs
    exact habs.trans (mul_le_mul_of_nonneg_right hsmall hMc)
  obtain ⟨x, hx, hxeq⟩ := StatementAudit.maxOn_attained
    (Cylinder.slab_bounded isBounded_ball).isCompact_closure
    hcoreNonempty hcontC.abs
  have hrepBase : scalarMap (weight hc hm hM hn hE ell) (F ell)
      =ᵐ[volume.restrict (CorePotential.core n)] f ell :=
    ae_restrict_of_ae_restrict_of_subset (core_subset_domain hm)
      ((weight hc hm hM hn hE ell).ae_iff.mp (hf ell hell).2.2.1)
  have hrepV : scalarMap V (coreRestriction hc hm hM hn hE V ell (F ell))
      =ᵐ[V.measure] f ell :=
    (restrictTo_scalar (weight hc hm hM hn hE ell) V (core_subset_domain hm)
      (F ell)).trans (V.ae_iff.mpr hrepBase)
  have hi : MemLp (f ell) 2 V.measure :=
    MemLp.ae_eq hrepV (Lp.memLp (scalarMap V
      (coreRestriction hc hm hM hn hE V ell (F ell))))
  have heqLp : hi.toLp (f ell) =
      scalarMap V (coreRestriction hc hm hM hn hE V ell (F ell)) :=
    Lp.ext (hi.coeFn_toLp.trans hrepV.symm)
  have hnorm' : ‖hi.toLp (f ell)‖ ≤ Q := by rwa [heqLp]
  have hsqrt : Real.sqrt (Real.exp 1 * firstValue hc hm hM hn hE ell) ≤ CL := by
    apply Real.sqrt_le_sqrt
    exact mul_le_mul_of_nonneg_left hval (Real.exp_pos 1).le
  have hLipRel : LipschitzOnWith ⟨CL * M, mul_nonneg hCL hM0⟩
      (f ell) (closure (domain n m)) := by
    apply (hf ell hell).1.weaken
    apply (NNReal.coe_le_coe).mp
    change Real.sqrt (Real.exp 1 * firstValue hc hm hM hn hE ell) * M ≤ CL * M
    exact mul_le_mul_of_nonneg_right hsqrt hM0
  have hsq := ConvexDomain.relative_max_square_bound V
    (slab_open isOpen_ball) (Cylinder.slab_convex (convex_ball 0 _))
    hr hrR hinner houter (closure_mono (core_subset_domain hm))
    hM0 hMc hQ hCL habs2 ⟨x, hx, hxeq⟩ hLipRel hi hnorm'
  have hsq' : M ^ 2 * kappa ≤ 16 * Q ^ 2 := by
    simpa only [rho, kappa] using hsq
  have hsqrtK : 0 < Real.sqrt kappa := Real.sqrt_pos.mpr hkappa
  have hprod : M * Real.sqrt kappa ≤ 4 * Q := by
    apply (sq_le_sq₀ (mul_nonneg hM0 hsqrtK.le) (mul_nonneg (by norm_num) hQ)).mp
    rw [mul_pow, Real.sq_sqrt hkappa.le]
    nlinarith
  have hMS : M ≤ S := by
    dsimp only [S]
    exact (le_div_iff₀ hsqrtK).2 (by simpa only [mul_comm] using hprod)
  have hLipCommon : LipschitzOnWith L.toNNReal (f ell) (closure (domain n m)) := by
    apply hLipRel.weaken
    apply (NNReal.coe_le_coe).mp
    change CL * M ≤ (L.toNNReal : ℝ)
    rw [Real.coe_toNNReal _ hL]
    dsimp only [L]
    exact mul_le_mul_of_nonneg_left hMS hCL
  exact ⟨hMS, hLipCommon,
    (hf ell hell).2.2.1, (hf ell hell).2.2.2⟩

/-- The signed fixed-core L2 limit has a unique common-Lipschitz
representative, and the entire real-parameter family converges to it uniformly
on the closed core. -/
theorem oriented_family_core_uniform
    (he : ∀ z, E (reflection n z) = E z)
    (hV : ConvexOn ℝ univ E)
    {V : Weight (CorePotential.core n)} {u : graph V}
    (F : ∀ ell : ℝ, graph (weight hc hm hM hn hE ell))
    (hO : OrientedLimit hc hm hM hn hE he V u F) :
    ∃ f : ℝ → Space (n + 1) → ℝ, ∃ phi : Space (n + 1) → ℝ,
      ∃ e : ℝ → ℝ, ∃ S L : ℝ, Tendsto e atTop (𝓝 0) ∧ 0 ≤ S ∧ 0 ≤ L ∧
      (∀ᶠ ell : ℝ in atTop,
        let M := (eLpNorm
          (scalarMap (weight hc hm hM hn hE ell) (F ell))
          (⊤ : ENNReal) (weight hc hm hM hn hE ell).measure).toReal
        M ≤ S ∧
        LipschitzOnWith L.toNNReal (f ell) (closure (domain n m)) ∧
        scalarMap (weight hc hm hM hn hE ell) (F ell)
          =ᵐ[(weight hc hm hM hn hE ell).measure] f ell ∧
        maxOn (closure (domain n m)) (fun z => |f ell z|) = M) ∧
      (∀ᶠ ell : ℝ in atTop,
        maxOn (closure (domain n m)) (fun z => |f ell z|) ≤
          (1 + e ell) *
            maxOn (closure (CorePotential.core n)) (fun z => |f ell z|)) ∧
      LipschitzOnWith L.toNNReal phi (closure (CorePotential.core n)) ∧
      scalarMap V u =ᵐ[V.measure] phi ∧
      TendstoUniformlyOn f phi atTop (closure (CorePotential.core n)) := by
  obtain ⟨f, e, S, L, he0, hS, hL, hgood, habsorb⟩ :=
    oriented_family_uniform_bounds hc hm hM hn hE he hV F hO
  obtain ⟨A, hA⟩ := eventually_atTop.1 hgood
  let ell : ℕ → ℝ := fun j => A + j
  have hell : Tendsto ell atTop atTop := by
    simpa only [ell, add_comm] using
      (Filter.tendsto_atTop_add_const_right atTop A
        (tendsto_natCast_atTop_atTop (R := ℝ)))
  have hgoodN (j : ℕ) := hA (ell j) (by
    dsimp only [ell]
    linarith [Nat.cast_nonneg j (α := ℝ)])
  let v : ℕ → Space (n + 1) → ℝ := fun j => f (ell j)
  have hvLip (j : ℕ) : LipschitzOnWith L.toNNReal (v j)
      (closure (CorePotential.core n)) :=
    (hgoodN j).2.1.mono (closure_mono (core_subset_domain hm))
  let q : ℕ → Lp ℝ 2 V.measure := fun j =>
    scalarMap V (coreRestriction hc hm hM hn hE V (ell j) (F (ell j)))
  have hvRep (j : ℕ) : (q j : Space (n + 1) → ℝ) =ᵐ[V.measure] v j := by
    have hbase : scalarMap (weight hc hm hM hn hE (ell j)) (F (ell j))
        =ᵐ[volume.restrict (CorePotential.core n)] f (ell j) :=
      ae_restrict_of_ae_restrict_of_subset (core_subset_domain hm)
        ((weight hc hm hM hn hE (ell j)).ae_iff.mp (hgoodN j).2.2.1)
    exact (restrictTo_scalar (weight hc hm hM hn hE (ell j)) V
      (core_subset_domain hm) (F (ell j))).trans (V.ae_iff.mpr hbase)
  have hvMem (j : ℕ) : MemLp (v j) 2 V.measure :=
    MemLp.ae_eq (hvRep j) (Lp.memLp (q j))
  have hvLp (j : ℕ) : (hvMem j).toLp (v j) = q j :=
    Lp.ext ((hvMem j).coeFn_toLp.trans (hvRep j).symm)
  have hq : Tendsto q atTop (𝓝 (scalarMap V u)) := hO.core.comp hell
  have huMem : MemLp (scalarMap V u : Space (n + 1) → ℝ) 2 V.measure :=
    Lp.memLp (scalarMap V u)
  have huLp : huMem.toLp (scalarMap V u : Space (n + 1) → ℝ) = scalarMap V u :=
    Lp.ext huMem.coeFn_toLp
  have hseq : Tendsto (fun j => (hvMem j).toLp (v j)) atTop
      (𝓝 (huMem.toLp (scalarMap V u : Space (n + 1) → ℝ))) := by
    simpa only [hvLp, huLp] using hq
  obtain ⟨phi, hphiLip, hvUniform, hphiRep, _⟩ :=
    ConvexDomain.fixed_domain_weighted_uniform_upgrade_raw V
      (slab_open isOpen_ball) (Cylinder.slab_bounded isBounded_ball)
      (Cylinder.slab_convex (convex_ball 0 _))
      (slab_nonempty (by norm_num : (-4 : ℝ) < 4)
        (nonempty_ball.mpr (CoreMarginal.radius_pos hn)))
      hvLip hvMem huMem hseq
  have hrepAll : ∀ᶠ ell : ℝ in atTop,
      ((fun ell => scalarMap V
        (coreRestriction hc hm hM hn hE V ell (F ell))) ell :
          Space (n + 1) → ℝ) =ᵐ[V.measure] f ell := by
    filter_upwards [hgood] with ell hg
    have hbase : scalarMap (weight hc hm hM hn hE ell) (F ell)
        =ᵐ[volume.restrict (CorePotential.core n)] f ell :=
      ae_restrict_of_ae_restrict_of_subset (core_subset_domain hm)
        ((weight hc hm hM hn hE ell).ae_iff.mp hg.2.2.1)
    exact (restrictTo_scalar (weight hc hm hM hn hE ell) V
      (core_subset_domain hm) (F ell)).trans (V.ae_iff.mpr hbase)
  have hfullLip : ∀ᶠ ell : ℝ in atTop,
      LipschitzOnWith L.toNNReal (f ell) (closure (CorePotential.core n)) :=
    hgood.mono fun _ hg => hg.2.1.mono (closure_mono (core_subset_domain hm))
  obtain ⟨a, haK, r, R, hr, hrR, hinner, houter⟩ :=
    ConvexDomain.exists_inner_outer_balls (K := CorePotential.core n)
      (slab_open isOpen_ball)
      (Cylinder.slab_bounded isBounded_ball)
      (slab_nonempty (by norm_num : (-4 : ℝ) < 4)
        (nonempty_ball.mpr (CoreMarginal.radius_pos hn)))
  have huniform := ConvexDomain.tendstoUniformlyOn_of_eventually_lipschitz_l2 V
    (slab_open isOpen_ball) (Cylinder.slab_convex (convex_ball 0 _))
    hr hrR hinner houter
    hfullLip hphiLip
    (fun ell => scalarMap V (coreRestriction hc hm hM hn hE V ell (F ell)))
    (scalarMap V u) hrepAll hphiRep hO.core
  exact ⟨f, phi, e, S, L, he0, hS, hL, hgood, habsorb,
    hphiLip, hphiRep, huniform⟩

/-- Uniform convergence on the core and wing absorption force both the core
and full-cylinder absolute maxima to converge to the same positive limit. -/
theorem oriented_family_maxima
    (he : ∀ z, E (reflection n z) = E z)
    (hV : ConvexOn ℝ univ E)
    {V : Weight (CorePotential.core n)} {u : graph V}
    (F : ∀ ell : ℝ, graph (weight hc hm hM hn hE ell))
    (hO : OrientedLimit hc hm hM hn hE he V u F) :
    ∃ f : ℝ → Space (n + 1) → ℝ, ∃ phi : Space (n + 1) → ℝ,
      let Mc : ℝ → ℝ := fun ell =>
        maxOn (closure (CorePotential.core n)) (fun z => |f ell z|)
      let M : ℝ → ℝ := fun ell =>
        maxOn (closure (domain n m)) (fun z => |f ell z|)
      let M0 : ℝ := maxOn (closure (CorePotential.core n)) (fun z => |phi z|)
      0 < M0 ∧ ContinuousOn phi (closure (CorePotential.core n)) ∧
      Tendsto Mc atTop (𝓝 M0) ∧ Tendsto M atTop (𝓝 M0) ∧
      TendstoUniformlyOn f phi atTop (closure (CorePotential.core n)) ∧
      scalarMap V u =ᵐ[V.measure] phi ∧
      (∀ᶠ ell : ℝ in atTop,
        ContinuousOn (f ell) (closure (domain n m)) ∧
        scalarMap (weight hc hm hM hn hE ell) (F ell)
          =ᵐ[(weight hc hm hM hn hE ell).measure] f ell) := by
  obtain ⟨f, phi, e, S, L, he0, hS, hL, hgood, habsorb,
      hphiLip, hphiRep, huniform⟩ :=
    oriented_family_core_uniform hc hm hM hn hE he hV F hO
  let C : Set (Space (n + 1)) := closure (CorePotential.core n)
  let D : Set (Space (n + 1)) := closure (domain n m)
  let Mc : ℝ → ℝ := fun ell => maxOn C (fun z => |f ell z|)
  let M : ℝ → ℝ := fun ell => maxOn D (fun z => |f ell z|)
  let M0 : ℝ := maxOn C (fun z => |phi z|)
  have hCc : IsCompact C := (Cylinder.slab_bounded isBounded_ball).isCompact_closure
  have hCn : C.Nonempty :=
    (slab_nonempty (by norm_num : (-4 : ℝ) < 4)
      (nonempty_ball.mpr (CoreMarginal.radius_pos hn))).mono subset_closure
  have hDc : IsCompact D := (domain_bounded n m).isCompact_closure
  have hDn : D.Nonempty := (domain_nonempty hn hm).mono subset_closure
  have hcont : ∀ᶠ ell : ℝ in atTop, ContinuousOn (f ell) D :=
    hgood.mono fun _ hg => hg.2.1.continuousOn
  have hdata : ∀ᶠ ell : ℝ in atTop,
      ContinuousOn (f ell) D ∧
      scalarMap (weight hc hm hM hn hE ell) (F ell)
        =ᵐ[(weight hc hm hM hn hE ell).measure] f ell :=
    hgood.mono fun _ hg => ⟨hg.2.1.continuousOn, hg.2.2.1⟩
  have hMc : Tendsto Mc atTop (𝓝 M0) := by
    apply Metric.tendsto_nhds.mpr
    intro eps heps
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp huniform (eps / 2) (half_pos heps),
      hcont] with ell hu hfcont
    rw [Real.dist_eq]
    refine (maxOn_stability hCc hCn
      (hfcont.mono (closure_mono (core_subset_domain hm))).abs
      hphiLip.continuousOn.abs (ε := eps / 2) ?_).trans_lt (half_lt_self heps)
    intro x hx
    exact (abs_abs_sub_abs_le_abs_sub (f ell x) (phi x)).trans
      (by simpa only [Real.dist_eq, abs_sub_comm] using (hu x hx).le)
  have hM0 : 0 < M0 := by
    have hM0nonneg : 0 ≤ M0 := by
      have hCn' := hCn
      obtain ⟨x, hx⟩ := hCn'
      exact (abs_nonneg (phi x)).trans
        ((StatementAudit.maxOn_isLUB hCc hCn hphiLip.continuousOn.abs).1 ⟨x, hx, rfl⟩)
    refine hM0nonneg.lt_of_ne ?_
    intro hzero
    have hpoint : ∀ x ∈ C, phi x = 0 := by
      intro x hx
      have hle := (StatementAudit.maxOn_isLUB hCc hCn hphiLip.continuousOn.abs).1
        ⟨x, hx, rfl⟩
      change |phi x| ≤ M0 at hle
      rw [← hzero] at hle
      exact abs_eq_zero.mp (le_antisymm hle (abs_nonneg _))
    have hphiZero : phi =ᵐ[V.measure] (fun _ => 0) :=
      V.ae_iff.mpr ((ae_restrict_mem (slab_open isOpen_ball).measurableSet).mono
        fun x hx => hpoint x (subset_closure hx))
    have huZero : scalarMap V u = 0 := by
      apply Lp.ext
      exact hphiRep.trans (hphiZero.trans
        (Lp.coeFn_zero ℝ 2 V.measure).symm)
    have : ‖scalarMap V u‖ = 0 := by rw [huZero, norm_zero]
    linarith [hO.core_unit]
  have hMcM : ∀ᶠ ell : ℝ in atTop, Mc ell ≤ M ell := by
    filter_upwards [hcont] with ell hfcont
    obtain ⟨x, hx, hxeq⟩ := StatementAudit.maxOn_attained hCc hCn
      (hfcont.mono (closure_mono (core_subset_domain hm))).abs
    change maxOn C (fun z => |f ell z|) ≤ maxOn D (fun z => |f ell z|)
    rw [← hxeq]
    exact (StatementAudit.maxOn_isLUB hDc hDn hfcont.abs).1
      ⟨x, closure_mono (core_subset_domain hm) hx, rfl⟩
  have hMupper : ∀ᶠ ell : ℝ in atTop, M ell ≤ (1 + e ell) * Mc ell := by
    simpa only [M, Mc, C, D] using habsorb
  have hfactor : Tendsto (fun ell => (1 + e ell) * Mc ell) atTop (𝓝 M0) := by
    convert (he0.const_add 1).mul hMc using 1 <;> norm_num
  have hM : Tendsto M atTop (𝓝 M0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hMc hfactor hMcM hMupper
  refine ⟨f, phi, ?_⟩
  dsimp only [Mc, M, M0, C, D]
  refine ⟨hM0, hphiLip.continuousOn, hMc, hM, huniform, hphiRep, ?_⟩
  exact hdata

/-- Division by the positive convergent full maxima preserves uniform
convergence of the restrictions to the fixed core. -/
theorem oriented_family_normalized_core_uniform
    (he : ∀ z, E (reflection n z) = E z)
    (hV : ConvexOn ℝ univ E)
    {V : Weight (CorePotential.core n)} {u : graph V}
    (F : ∀ ell : ℝ, graph (weight hc hm hM hn hE ell))
    (hO : OrientedLimit hc hm hM hn hE he V u F) :
    ∃ f : ℝ → Space (n + 1) → ℝ, ∃ phi : Space (n + 1) → ℝ,
      let M : ℝ → ℝ := fun ell =>
        maxOn (closure (domain n m)) (fun z => |f ell z|)
      let M0 : ℝ := maxOn (closure (CorePotential.core n)) (fun z => |phi z|)
      0 < M0 ∧ ContinuousOn phi (closure (CorePotential.core n)) ∧
      scalarMap V u =ᵐ[V.measure] phi ∧
      (∀ᶠ ell : ℝ in atTop, 0 < M ell) ∧
      TendstoUniformlyOn (fun ell z => f ell z / M ell)
        (fun z => phi z / M0) atTop (closure (CorePotential.core n)) ∧
      (∀ᶠ ell : ℝ in atTop,
        ContinuousOn (f ell) (closure (domain n m)) ∧
        scalarMap (weight hc hm hM hn hE ell) (F ell)
          =ᵐ[(weight hc hm hM hn hE ell).measure] f ell) := by
  obtain ⟨f, phi, hM0, hphiCont, hMc, hM, huniform, hphiRep, hdata⟩ :=
    oriented_family_maxima hc hm hM hn hE he hV F hO
  let C : Set (Space (n + 1)) := closure (CorePotential.core n)
  let M : ℝ → ℝ := fun ell => maxOn (closure (domain n m)) (fun z => |f ell z|)
  let M0 : ℝ := maxOn C (fun z => |phi z|)
  have hCc : IsCompact C := (Cylinder.slab_bounded isBounded_ball).isCompact_closure
  have hCn : C.Nonempty :=
    (slab_nonempty (by norm_num : (-4 : ℝ) < 4)
      (nonempty_ball.mpr (CoreMarginal.radius_pos hn))).mono subset_closure
  have hphiContC : ContinuousOn phi C := by simpa only [C] using hphiCont
  have hphiBound : ∀ x ∈ C, |phi x| ≤ M0 := fun x hx =>
    (StatementAudit.maxOn_isLUB hCc hCn hphiContC.abs).1 ⟨x, hx, rfl⟩
  have hMpos : ∀ᶠ ell : ℝ in atTop, 0 < M ell :=
    hM.eventually (eventually_gt_nhds hM0)
  have hnorm : TendstoUniformlyOn (fun ell z => f ell z / M ell)
      (fun z => phi z / M0) atTop C := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro eps heps
    let delta : ℝ := eps * M0 / 8
    have hdelta : 0 < delta := by dsimp only [delta]; positivity
    have hhalf : 0 < M0 / 2 := half_pos hM0
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp huniform delta hdelta,
      hM.eventually (Metric.ball_mem_nhds M0 (lt_min hdelta hhalf))] with ell hfu hMm
    intro x hx
    rw [Real.dist_eq, abs_sub_comm]
    have hMdiff : |M ell - M0| < min delta (M0 / 2) := by
      simpa only [mem_ball, Real.dist_eq] using hMm
    have hMhalf : M0 / 2 ≤ M ell := by
      have := (abs_lt.mp (hMdiff.trans_le (min_le_right _ _))).1
      linarith
    have hq := quotient_error_of_half_le (a := f ell x) (A := phi x) hM0 hMhalf
    have hfdiff : |f ell x - phi x| ≤ delta := by
      simpa only [Real.dist_eq, abs_sub_comm] using (hfu x hx).le
    have hMdiff' : |M ell - M0| ≤ delta :=
      hMdiff.le.trans (min_le_left _ _)
    calc
      |f ell x / M ell - phi x / M0| ≤
          (2 / M0) * |f ell x - phi x| +
            (2 * |phi x| / M0 ^ 2) * |M ell - M0| := hq
      _ ≤ (2 / M0) * delta + (2 * M0 / M0 ^ 2) * delta := by
        gcongr
        exact hphiBound x hx
      _ = eps / 2 := by
        dsimp only [delta]
        field_simp [ne_of_gt hM0]
        convert (mul_div_cancel_right₀ (8 : ℝ) (ne_of_gt hM0)) using 1 <;> norm_num <;> ring
      _ < eps := half_lt_self heps
  exact ⟨f, phi, hM0, hphiCont, hphiRep, hMpos, hnorm, hdata⟩

/-- An odd actual wing eigenpair with the oriented half signs has the unique
continuous representative that is pointwise odd, strictly positive on the
positive half, and normalized by its actual essential supremum. -/
theorem actual_wing_odd_normalization
    (he : ∀ z, E (reflection n z) = E z)
    (hV : ConvexOn ℝ univ E) {ell lam : ℝ} (hell : 0 < ell) (hlam : 0 < lam)
    (F : graph (weight hc hm hM hn hE ell))
    (hF : IsFormEigenfunction (weight hc hm hM hn hE ell) lam F)
    (hodd : reflectGraph hc hm hM hn hE he ell F = -F)
    (hsigns : HasHalfSigns hc hm hM hn hE ell F) :
    let M := (eLpNorm
      (scalarMap (weight hc hm hM hn hE ell) F)
      (⊤ : ENNReal) (weight hc hm hM hn hE ell).measure).toReal
    ∃ f : Space (n + 1) → ℝ,
      LipschitzOnWith
        ⟨Real.sqrt (Real.exp 1 * lam) * M, by positivity⟩ f
        (closure (domain n m)) ∧
      scalarMap (weight hc hm hM hn hE ell) F
        =ᵐ[volume.restrict (domain n m)] f ∧
      (∀ z ∈ closure (domain n m), f (reflection n z) = -f z) ∧
      (∀ y ∈ closure (ball (0 : Space n) (2 * Real.sqrt n)),
        f (point n (0, y)) = 0) ∧
      (∀ z ∈ Cylinder.domain (4 + length m)
        (ball (0 : Space n) (2 * Real.sqrt n)), 0 < f z) ∧
      maxOn (closure (domain n m)) f = M ∧ 0 < M ∧
      maxOn (closure (domain n m)) (fun z => |f z|) = M ∧
      maxOn (closure (domain n m)) (fun z => f z / M) = 1 := by
  dsimp only
  let W := weight hc hm hM hn hE ell
  let A := 4 + length m
  let B := ball (0 : Space n) (2 * Real.sqrt n)
  let M0 := (eLpNorm (scalarMap W F) (⊤ : ENNReal) W.measure).toReal
  let L : ℝ≥0 := ⟨Real.sqrt (Real.exp 1 * lam) * M0, by positivity⟩
  have hA : 0 < A := by
    dsimp only [A]
    linarith [length_pos hm]
  have hB : B.Nonempty := by
    dsimp only [B]
    exact nonempty_ball.mpr (CoreMarginal.radius_pos hn)
  have hdomain : domain n m = slab (-A) A B := by
    dsimp only [A, B]
    exact domain_eq_symmetric n m
  obtain ⟨J, hJ⟩ := potential_lipschitzOn hc hm hM hE ell
  have hsub : domain n m ⊆ neighborhood n m :=
    subset_closure.trans (closure_domain_subset_neighborhood hn m)
  have hUL0 : LipschitzOnWith J (potential E c m ell) (domain n m) := hJ.mono hsub
  have hUL : LipschitzOnWith J (potential E c m ell) (slab (-A) A B) := by
    rwa [← hdomain]
  have hUc : ConvexOn ℝ (domain n m) (potential E c m ell) := by
    have hp := potential_convex hc hm hM hV hell.le
    refine ⟨Cylinder.slab_convex (convex_ball 0 _), ?_⟩
    intro x hx y hy a b ha hb hab
    exact hp.2 (hsub hx) (hsub hy) ha hb hab
  have hdensity : (fun z => (W.density z : ℝ)) =ᵐ[volume.restrict (domain n m)]
      (fun z => Real.exp (-potential E c m ell z)) := by
    filter_upwards [weight_density hc hm hM hn hE ell] with z hz
    change (W.density z : ℝ) = Real.exp (-potential E c m ell z)
    rw [show (W.density z : ℝ) = Wing.density E c m ell z by
      simpa only [W] using hz]
    rfl
  have hclosure := (actual_neumann_eigen_gradient W (Nat.succ_pos n)
    (domain_open n m) (domain_bounded n m)
    (Cylinder.slab_convex (convex_ball 0 _)) (domain_nonempty hn hm)
    hUL0 hUc hdensity hlam hF).1
  have hu : HasH1Gradient (slab (-A) A B) (scalarMap W F) (gradientMap W F) := by
    rw [← hdomain]
    exact hasH1Gradient W F
  have hunonzero : Sobolev.ofHasH1Gradient hu ≠ 0 := by
    intro hz
    apply hF.1
    apply Lp.ext
    apply W.ae_iff.mpr
    have hs := Sobolev.scalar_ofHasH1Gradient hu
    rw [hz] at hs
    have hs0 : (fun _ : Space (n + 1) => 0) =ᵐ[
        volume.restrict (slab (-A) A B)] scalarMap W F :=
      (Lp.coeFn_zero ℝ 2 (volume.restrict (slab (-A) A B))).symm.trans hs
    have hsD : (fun _ : Space (n + 1) => 0) =ᵐ[
        volume.restrict (domain n m)] scalarMap W F := by
      simpa only [hdomain] using hs0
    exact hsD.symm.trans (EventuallyEq.symm
      (W.ae_iff.mp (Lp.coeFn_zero ℝ 2 W.measure)))
  have heigen : ∀ (v : Space (n + 1) → ℝ)
      (H : Space (n + 1) → Space (n + 1)),
      HasH1Gradient (slab (-A) A B) v H →
      (∫ z in slab (-A) A B,
          Real.exp (-potential E c m ell z) * inner ℝ (gradientMap W F z) (H z)) =
        lam * ∫ z in slab (-A) A B,
          Real.exp (-potential E c m ell z) * scalarMap W F z * v z := by
    intro v H hv
    have hv' : HasH1Gradient (domain n m) v H := by rwa [hdomain]
    have heW := form_weak_pair_test W F hv'
      ((variational_energy W F (ofHasH1Gradient W hv')).symm.trans
        (hF.2 (ofHasH1Gradient W hv')))
    rw [W.integral_density, W.integral_density] at heW
    simp only [smul_eq_mul] at heW
    have hleft :
        (∫ z in domain n m,
          Real.exp (-potential E c m ell z) * inner ℝ (gradientMap W F z) (H z)) =
        ∫ z in domain n m,
          (W.density z : ℝ) * inner ℝ (gradientMap W F z) (H z) := by
      apply integral_congr_ae
      filter_upwards [hdensity] with z hz
      rw [hz]
    have hright :
        (∫ z in domain n m,
          (W.density z : ℝ) * (scalarMap W F z * v z)) =
        ∫ z in domain n m,
          Real.exp (-potential E c m ell z) * scalarMap W F z * v z := by
      apply integral_congr_ae
      filter_upwards [hdensity] with z hz
      rw [hz]
      ring
    rw [← hdomain]
    exact hleft.trans (heW.trans (congrArg (fun t => lam * t) hright))
  have hoddW : (fun z => scalarMap W F (reflection n z)) =ᵐ[W.measure]
      (fun z => -scalarMap W F z) := by
    have hr := reflectGraph_scalar hc hm hM hn hE he ell F
    rw [hodd, map_neg] at hr
    exact hr.symm.trans (Lp.coeFn_neg _)
  have hoddV : (fun z => scalarMap W F (reflection n z))
      =ᵐ[volume.restrict (slab (-A) A B)] (fun z => -scalarMap W F z) := by
    rw [← hdomain]
    exact W.ae_iff.mp hoddW
  have hgradW : ∀ᵐ z ∂W.measure, ‖gradientMap W F z‖ ≤ (L : ℝ) := by
    simpa only [L, M0] using graph_gradient_bound_of_closure_lipschitz W
      (domain_open n m) (domain_bounded n m) F hclosure
  have hgradV : ∀ᵐ z ∂volume.restrict (slab (-A) A B),
      ‖gradientMap W F z‖ ≤ (L : ℝ) := by
    rw [← hdomain]
    exact W.ae_iff.mp hgradW
  have hnonneg : ∀ᵐ z ∂volume.restrict (Cylinder.domain A B),
      0 ≤ scalarMap W F z := by
    simpa only [A, B, W] using hsigns.1.mono fun z hz => hz.le
  obtain ⟨f, M, W', hW'density, hW'sym, hfLip, hrep, hunique, hfodd,
      hfzero, hfpos, hMmax, hMpos, hmaxabs, hmaxone, hfdivpos, hmem,
      hessW', hnormgrad, heigennorm, hweighted, hfirst, hsimple⟩ :=
    Cylinder.odd_eigenfunction_normalization hA isOpen_ball isBounded_ball
      (convex_ball 0 _) hB hUL (potential_even he c m ell) hu hunonzero
      hlam.le heigen hoddV hnonneg hgradV
  have hbase : MemLp (scalarMap W F) 2 (volume.restrict (domain n m)) :=
    W.memLp_iff.mp (Lp.memLp (scalarMap W F))
  have hess : maxOn (closure (domain n m)) (fun z => |f z|) = M0 := by
    have h := (continuous_closure_essential_norm_raw W (domain_open n m)
      (domain_bounded n m) (domain_nonempty hn hm) hbase
      (by simpa only [hdomain] using hfLip.continuousOn)
      (by simpa only [hdomain] using hrep)).2
    simpa only [M0, Real.norm_eq_abs] using h
  have hMM0 : M = M0 := by
    have hm' : maxOn (closure (domain n m)) (fun z => |f z|) = M := by
      simpa only [B, ← hdomain] using hmaxabs
    exact hm'.symm.trans hess
  rw [hMM0] at hMmax hMpos hmaxabs hmaxone
  refine ⟨f, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [L, M0, W, B, ← hdomain] using hfLip
  · simpa only [W, B, ← hdomain] using hrep
  · simpa only [B, ← hdomain] using hfodd
  · simpa only [B] using hfzero
  · simpa only [A, B] using hfpos
  · simpa only [M0, W, B, ← hdomain] using hMmax.symm
  · simpa only [M0, W] using hMpos
  · simpa only [M0, W, B, ← hdomain] using hmaxabs
  · simpa only [M0, W, B, ← hdomain] using hmaxone

/-- The same pointwise normalization for the actual core eigenpair, allowing
the core density to differ from `exp (-E)` by its fixed positive normalizing
constant. -/
theorem actual_core_odd_normalization
    (hn : 0 < n) (hE : LipschitzWith K E)
    (he : ∀ z, E (reflection n z) = E z)
    (hV : ConvexOn ℝ univ E)
    {V : Weight (CorePotential.core n)}
    (hsym : (fun z => V.density (reflection n z)) =ᵐ[
      volume.restrict (CorePotential.core n)] V.density)
    {a lam : ℝ} (ha : 0 < a) (hlam : 0 < lam)
    (hscale : coreDensity E =ᵐ[volume.restrict (CorePotential.core n)]
      (fun z => a * (V.density z : ℝ)))
    (F : graph V) (hF : IsFormEigenfunction V lam F)
    (hodd : weightedGraphReflection V hsym F = -F)
    (hpositive : ∀ᵐ z ∂volume.restrict
      (Cylinder.domain 4 (ball (0 : Space n) (2 * Real.sqrt n))),
      0 < scalarMap V F z) :
    ∃ f : Space (n + 1) → ℝ, ∃ M : ℝ,
      ContinuousOn f (closure (CorePotential.core n)) ∧
      scalarMap V F =ᵐ[volume.restrict (CorePotential.core n)] f ∧
      (∀ z ∈ closure (CorePotential.core n), f (reflection n z) = -f z) ∧
      (∀ z ∈ Cylinder.domain 4 (ball (0 : Space n) (2 * Real.sqrt n)),
        0 < f z) ∧
      maxOn (closure (CorePotential.core n)) f = M ∧ 0 < M ∧
      maxOn (closure (CorePotential.core n)) (fun z => |f z|) = M ∧
      maxOn (closure (CorePotential.core n)) (fun z => f z / M) = 1 := by
  let B : Set (Space n) := ball 0 (2 * Real.sqrt n)
  let U : Space (n + 1) → ℝ := fun z => E z + Real.log a
  let M0 := (eLpNorm (scalarMap V F) (⊤ : ENNReal) V.measure).toReal
  let L : ℝ≥0 := ⟨Real.sqrt (Real.exp 1 * lam) * M0, by positivity⟩
  have hdomain : CorePotential.core n = slab (-4) 4 B := rfl
  have hUL : LipschitzOnWith K U (CorePotential.core n) := by
    intro x hx y hy
    simpa only [U, edist_dist, Real.dist_eq, add_sub_add_right_eq_sub] using hE x y
  have hUc : ConvexOn ℝ (CorePotential.core n) U := by
    refine ⟨Cylinder.slab_convex (convex_ball 0 _), ?_⟩
    intro x hx y hy s t hs ht hst
    have h := hV.2 (mem_univ x) (mem_univ y) hs ht hst
    simp only [smul_eq_mul] at h ⊢
    calc
      E (s • x + t • y) + Real.log a ≤
          s * E x + t * E y + Real.log a := by
            simpa only [add_comm] using add_le_add_right h (Real.log a)
      _ = s * E x + t * E y + (s + t) * Real.log a := by rw [hst]; ring
      _ = s * (E x + Real.log a) + t * (E y + Real.log a) := by ring
  have hdensity : (fun z => (V.density z : ℝ)) =ᵐ[
      volume.restrict (CorePotential.core n)] (fun z => Real.exp (-U z)) := by
    filter_upwards [hscale] with z hz
    change (V.density z : ℝ) = Real.exp (-(E z + Real.log a))
    change Real.exp (-E z) = a * (V.density z : ℝ) at hz
    rw [neg_add_rev, Real.exp_add, Real.exp_neg, Real.exp_log ha]
    rw [inv_mul_eq_div]
    exact (eq_div_iff (ne_of_gt ha)).2 (by simpa only [mul_comm] using hz.symm)
  have hclosure := (actual_neumann_eigen_gradient V (Nat.succ_pos n)
    (slab_open isOpen_ball) (Cylinder.slab_bounded isBounded_ball)
    (Cylinder.slab_convex (convex_ball 0 _))
    (slab_nonempty (by norm_num : (-4 : ℝ) < 4)
      (nonempty_ball.mpr (CoreMarginal.radius_pos hn)))
    hUL hUc hdensity hlam hF).1
  have hu : HasH1Gradient (slab (-4) 4 B) (scalarMap V F) (gradientMap V F) := by
    rw [← hdomain]
    exact hasH1Gradient V F
  have hunonzero : Sobolev.ofHasH1Gradient hu ≠ 0 := by
    intro hz
    apply hF.1
    apply Lp.ext
    apply V.ae_iff.mpr
    have hs := Sobolev.scalar_ofHasH1Gradient hu
    rw [hz] at hs
    have hs0 : (fun _ : Space (n + 1) => 0) =ᵐ[
        volume.restrict (slab (-4) 4 B)] scalarMap V F :=
      (Lp.coeFn_zero ℝ 2 (volume.restrict (slab (-4) 4 B))).symm.trans hs
    have hzLp := V.ae_iff.mp (Lp.coeFn_zero ℝ 2 V.measure)
    filter_upwards [hs0, hzLp] with z hsz hz
    exact hsz.symm.trans hz.symm
  have heigen : ∀ (v : Space (n + 1) → ℝ)
      (H : Space (n + 1) → Space (n + 1)),
      HasH1Gradient (slab (-4) 4 B) v H →
      (∫ z in slab (-4) 4 B,
          Real.exp (-U z) * inner ℝ (gradientMap V F z) (H z)) =
        lam * ∫ z in slab (-4) 4 B,
          Real.exp (-U z) * scalarMap V F z * v z := by
    intro v H hv
    have hv' : HasH1Gradient (CorePotential.core n) v H := by rwa [hdomain]
    have heW := form_weak_pair_test V F hv'
      ((variational_energy V F (ofHasH1Gradient V hv')).symm.trans
        (hF.2 (ofHasH1Gradient V hv')))
    rw [V.integral_density, V.integral_density] at heW
    simp only [smul_eq_mul] at heW
    have hleft :
        (∫ z in CorePotential.core n,
          Real.exp (-U z) * inner ℝ (gradientMap V F z) (H z)) =
        ∫ z in CorePotential.core n,
          (V.density z : ℝ) * inner ℝ (gradientMap V F z) (H z) := by
      apply integral_congr_ae
      filter_upwards [hdensity] with z hz
      rw [hz]
    have hright :
        (∫ z in CorePotential.core n,
          (V.density z : ℝ) * (scalarMap V F z * v z)) =
        ∫ z in CorePotential.core n,
          Real.exp (-U z) * scalarMap V F z * v z := by
      apply integral_congr_ae
      filter_upwards [hdensity] with z hz
      rw [hz]
      ring
    rw [← hdomain]
    exact hleft.trans (heW.trans (congrArg (fun t => lam * t) hright))
  have hoddW : (fun z => scalarMap V F (reflection n z)) =ᵐ[V.measure]
      (fun z => -scalarMap V F z) := by
    have hsym' : (fun z => V.density (reflection n z)) =ᵐ[
        volume.restrict (slab (-4) 4 B)] V.density := by
      simpa only [B, ← hdomain] using hsym
    have hodd' : weightedGraphReflection V hsym' F = -F := by
      simpa only [B, ← hdomain] using hodd
    have hr := weightedGraphReflection_scalar V hsym' F
    rw [hodd'] at hr
    have hneg : ((scalarMap V (-F) : Lp ℝ 2 V.measure) : Space (n + 1) → ℝ)
        =ᵐ[V.measure] (fun z => -scalarMap V F z) := by
      rw [map_neg]
      exact Lp.coeFn_neg _
    exact hr.symm.trans hneg
  have hoddV : (fun z => scalarMap V F (reflection n z)) =ᵐ[
      volume.restrict (slab (-4) 4 B)] (fun z => -scalarMap V F z) := by
    rw [← hdomain]
    exact V.ae_iff.mp hoddW
  have hgradW : ∀ᵐ z ∂V.measure, ‖gradientMap V F z‖ ≤ (L : ℝ) := by
    simpa only [L, M0] using graph_gradient_bound_of_closure_lipschitz V
      (slab_open isOpen_ball) (Cylinder.slab_bounded isBounded_ball) F hclosure
  have hgradV : ∀ᵐ z ∂volume.restrict (slab (-4) 4 B),
      ‖gradientMap V F z‖ ≤ (L : ℝ) := by
    rw [← hdomain]
    exact V.ae_iff.mp hgradW
  have hnonneg : ∀ᵐ z ∂volume.restrict (Cylinder.domain 4 B),
      0 ≤ scalarMap V F z := by
    simpa only [B] using hpositive.mono fun _ h => h.le
  obtain ⟨f, M, W', hW'density, hW'sym, hfLip, hrep, hunique, hfodd,
      hfzero, hfpos, hMmax, hMpos, hmaxabs, hmaxone, hfdivpos, hmem,
      hessW', hnormgrad, heigennorm, hweighted, hfirst, hsimple⟩ :=
    Cylinder.odd_eigenfunction_normalization (by norm_num : (0 : ℝ) < 4)
      isOpen_ball isBounded_ball (convex_ball 0 _)
      (nonempty_ball.mpr (CoreMarginal.radius_pos hn)) hUL
      (fun z => by simp only [U, he z]) hu hunonzero hlam.le heigen hoddV hnonneg hgradV
  exact ⟨f, M, hfLip.continuousOn, by simpa only [B, ← hdomain] using hrep,
    by simpa only [B, ← hdomain] using hfodd, by simpa only [B] using hfpos,
    by simpa only [B, ← hdomain] using hMmax.symm, hMpos,
    by simpa only [B, ← hdomain] using hmaxabs,
    by simpa only [B, ← hdomain] using hmaxone⟩

/-- The eventual actual first wing functions have the pointwise odd positive
maximum-one normalization, using the same representatives as the uniform core
limit. -/
theorem oriented_family_pointwise_normalization
    (he : ∀ z, E (reflection n z) = E z)
    (hV : ConvexOn ℝ univ E)
    {V : Weight (CorePotential.core n)} {u : graph V}
    (F : ∀ ell : ℝ, graph (weight hc hm hM hn hE ell))
    (hO : OrientedLimit hc hm hM hn hE he V u F) :
    ∃ f : ℝ → Space (n + 1) → ℝ, ∃ phi : Space (n + 1) → ℝ, ∃ C : ℝ≥0,
      let M : ℝ → ℝ := fun ell =>
        maxOn (closure (domain n m)) (fun z => |f ell z|)
      let M0 : ℝ := maxOn (closure (CorePotential.core n)) (fun z => |phi z|)
      0 < M0 ∧ ContinuousOn phi (closure (CorePotential.core n)) ∧
      scalarMap V u =ᵐ[V.measure] phi ∧
      TendstoUniformlyOn (fun ell z => f ell z / M ell)
        (fun z => phi z / M0) atTop (closure (CorePotential.core n)) ∧
      (∀ᶠ ell : ℝ in atTop,
        Module.finrank ℝ (Variational.formEigenspace
          (scalarMap (weight hc hm hM hn hE ell))
          (firstValue hc hm hM hn hE ell)) = 1 ∧
        (∀ z ∈ closure (domain n m), f ell (reflection n z) = -f ell z) ∧
         (∀ z ∈ Cylinder.domain (4 + length m)
           (ball (0 : Space n) (2 * Real.sqrt n)), 0 < f ell z) ∧
         maxOn (closure (domain n m)) (f ell) = M ell ∧
         0 < M ell ∧
         maxOn (closure (domain n m)) (fun z => f ell z / M ell) = 1 ∧
         ContinuousOn (f ell) (closure (domain n m)) ∧
         scalarMap (weight hc hm hM hn hE ell) (F ell)
           =ᵐ[(weight hc hm hM hn hE ell).measure] f ell ∧
         HasH1Gradient (domain n m) (fun z => f ell z / M ell)
           (fun z => (M ell)⁻¹ •
             gradientMap (weight hc hm hM hn hE ell) (F ell) z) ∧
         LipschitzOnWith C (fun z => f ell z / M ell)
           (closure (domain n m))) ∧
      ∃ g : ℝ → ((closure (domain n m) : Set (Space (n + 1))) →ᵇ ℝ),
        (∀ᶠ ell : ℝ in atTop, ∀ z, g ell z = f ell z / M ell) ∧
        (∀ᶠ ell : ℝ in atTop,
          g ell ∈ closure {v :
              ((closure (domain n m) : Set (Space (n + 1))) →ᵇ ℝ) |
            (∀ z, v z ∈ Icc (-1 : ℝ) 1) ∧ LipschitzWith C v}) := by
  obtain ⟨f, phi, hM0, hphiCont, hphiRep, hMpos, hnorm, hdata⟩ :=
    oriented_family_normalized_core_uniform hc hm hM hn hE he hV F hO
  let D : Set (Space (n + 1)) := closure (domain n m)
  let M : ℝ → ℝ := fun ell => maxOn D (fun z => |f ell z|)
  let M0 : ℝ := maxOn (closure (CorePotential.core n)) (fun z => |phi z|)
  obtain ⟨L0, hL0, hvalues⟩ := hO.eigenvalues_bounded
  let C : ℝ≥0 := ⟨Real.sqrt (Real.exp 1 * L0), by positivity⟩
  have hDc : IsCompact D := (domain_bounded n m).isCompact_closure
  have hDn : D.Nonempty := (domain_nonempty hn hm).mono subset_closure
  have hpoint : ∀ᶠ ell : ℝ in atTop,
      Module.finrank ℝ (Variational.formEigenspace
        (scalarMap (weight hc hm hM hn hE ell))
        (firstValue hc hm hM hn hE ell)) = 1 ∧
      (∀ z ∈ D, f ell (reflection n z) = -f ell z) ∧
       (∀ z ∈ Cylinder.domain (4 + length m)
         (ball (0 : Space n) (2 * Real.sqrt n)), 0 < f ell z) ∧
       maxOn D (f ell) = M ell ∧ 0 < M ell ∧
       maxOn D (fun z => f ell z / M ell) = 1 ∧
       ContinuousOn (f ell) D ∧
       scalarMap (weight hc hm hM hn hE ell) (F ell)
         =ᵐ[(weight hc hm hM hn hE ell).measure] f ell ∧
       HasH1Gradient (domain n m) (fun z => f ell z / M ell)
         (fun z => (M ell)⁻¹ •
           gradientMap (weight hc hm hM hn hE ell) (F ell) z) ∧
       LipschitzOnWith C (fun z => f ell z / M ell) D := by
    filter_upwards [hO.simple_odd, hO.signs, hdata,
      eventually_gt_atTop (0 : ℝ), hvalues] with ell hs hsign hd hell hvalue
    obtain ⟨g, hgLip, hgRep, hgodd, hgzero, hgpos, hgmax, hgMpos,
        hgabs, hgnorm⟩ :=
      actual_wing_odd_normalization hc hm hM hn hE he hV hell
        (firstValue_pos hc hm hM hn hE ell) (F ell) (hO.eigen ell)
        (hs.2 (F ell) (hO.eigen ell)) hsign
    have hbase : scalarMap (weight hc hm hM hn hE ell) (F ell)
        =ᵐ[volume.restrict (domain n m)] f ell :=
      (weight hc hm hM hn hE ell).ae_iff.mp hd.2
    have hnormalized : HasH1Gradient (domain n m) (fun z => f ell z / M ell)
        (fun z => (M ell)⁻¹ •
          gradientMap (weight hc hm hM hn hE ell) (F ell) z) := by
      have hraw : HasH1Gradient (domain n m) (f ell)
          (gradientMap (weight hc hm hM hn hE ell) (F ell)) :=
        (WeightedSobolev.hasH1Gradient
          (weight hc hm hM hn hE ell) (F ell)).congr hbase .rfl
      have hs := HotSpots.HasH1Gradient.smul hraw (M ell)⁻¹
      convert hs using 1
      · funext z
        simp only [Pi.smul_apply, smul_eq_mul, div_eq_mul_inv]
        ring
      · rfl
    have heq : EqOn (f ell) g D :=
      StatementAudit.continuous_representatives_agree (domain_open n m)
        hd.1 hgLip.continuousOn (hbase.symm.trans hgRep)
    have href : MapsTo (reflection n) D D := by
      dsimp only [D]
      rw [domain_eq_symmetric n m]
      exact reflection_maps_closure_symmetric_slab
    have habsEq : maxOn D (fun z => |f ell z|) = maxOn D (fun z => |g z|) :=
      maxOn_congr_on fun z hz => congrArg abs (heq hz)
    have hMM : M ell = (eLpNorm
        (scalarMap (weight hc hm hM hn hE ell) (F ell))
        (⊤ : ENNReal) (weight hc hm hM hn hE ell).measure).toReal := by
      exact habsEq.trans hgabs
    have hsignedEq : maxOn D (f ell) = maxOn D g := maxOn_congr_on heq
    have hnormEq : maxOn D (fun z => f ell z / M ell) =
        maxOn D (fun z => g z /
          (eLpNorm (scalarMap (weight hc hm hM hn hE ell) (F ell))
            (⊤ : ENNReal) (weight hc hm hM hn hE ell).measure).toReal) := by
      apply maxOn_congr_on
      intro z hz
      change f ell z / M ell = g z / _
      rw [heq hz, hMM]
    have hMLip : 0 < M ell := by rwa [hMM]
    have hnormLip0 : LipschitzOnWith
        ⟨Real.sqrt (Real.exp 1 * firstValue hc hm hM hn hE ell), by positivity⟩
        (fun z => f ell z / M ell) D := by
      apply LipschitzOnWith.of_dist_le_mul
      intro x hx y hy
      have hraw := hgLip.dist_le_mul x hx y hy
      rw [Real.dist_eq] at hraw ⊢
      change |g x - g y| ≤
        (Real.sqrt (Real.exp 1 * firstValue hc hm hM hn hE ell) *
          (eLpNorm
            (scalarMap (weight hc hm hM hn hE ell) (F ell))
            (⊤ : ENNReal) (weight hc hm hM hn hE ell).measure).toReal) *
          dist x y at hraw
      rw [heq hx, heq hy, ← sub_div, abs_div, abs_of_pos hMLip]
      change |g x - g y| / M ell ≤
        Real.sqrt (Real.exp 1 * firstValue hc hm hM hn hE ell) * dist x y
      rw [div_le_iff₀ hMLip]
      calc
        |g x - g y| ≤
            (Real.sqrt (Real.exp 1 * firstValue hc hm hM hn hE ell) *
              (eLpNorm
                (scalarMap (weight hc hm hM hn hE ell) (F ell))
                (⊤ : ENNReal) (weight hc hm hM hn hE ell).measure).toReal) *
              dist x y := hraw
        _ = (Real.sqrt (Real.exp 1 * firstValue hc hm hM hn hE ell) * M ell) *
              dist x y := by rw [hMM]
        _ = Real.sqrt (Real.exp 1 * firstValue hc hm hM hn hE ell) *
              dist x y * M ell := by ring
    have hsqrt : Real.sqrt (Real.exp 1 * firstValue hc hm hM hn hE ell) ≤
        Real.sqrt (Real.exp 1 * L0) := by
      apply Real.sqrt_le_sqrt
      exact mul_le_mul_of_nonneg_left hvalue (Real.exp_pos 1).le
    have hnormLip : LipschitzOnWith C (fun z => f ell z / M ell) D := by
      apply hnormLip0.weaken
      exact_mod_cast hsqrt
    refine ⟨hs.1, ?_, ?_, ?_, ?_, ?_, hd.1, hd.2, hnormalized, hnormLip⟩
    · intro z hz
      calc
        f ell (reflection n z) = g (reflection n z) := heq (href hz)
        _ = -g z := hgodd z hz
        _ = -f ell z := congrArg Neg.neg (heq hz) |>.symm
    · intro z hz
      have hA : 0 < 4 + length m := by linarith [length_pos hm]
      have hzD : z ∈ D := by
        apply subset_closure
        rw [domain_eq_symmetric n m]
        exact Cylinder.slab_mono (by linarith) le_rfl hz
      rw [heq hzD]
      exact hgpos z hz
    · exact hsignedEq.trans (hgmax.trans hMM.symm)
    · rwa [hMM]
    · exact hnormEq.trans hgnorm
  have hgood : ∀ᶠ ell : ℝ in atTop,
      ContinuousOn (fun z => f ell z / M ell) D ∧
      LipschitzOnWith C (fun z => f ell z / M ell) D ∧
      ∀ z ∈ D, |f ell z / M ell| ≤ 1 := by
    filter_upwards [hpoint] with ell hp
    rcases hp with ⟨_hfin, _hodd, _hpos, _hmax, hMell, _hnorm,
      hfcont, _hrep, _hgradient, hfLip⟩
    refine ⟨hfLip.continuousOn, hfLip, ?_⟩
    intro z hz
    have hbound : |f ell z| ≤ M ell :=
      (StatementAudit.maxOn_isLUB hDc hDn hfcont.abs).1 ⟨z, hz, rfl⟩
    rw [abs_div, abs_of_pos hMell, div_le_iff₀ hMell]
    simpa only [one_mul] using hbound
  obtain ⟨g, hgeq, hgcompact⟩ :=
    CompactLipschitzFamily.eventually_precompact_restrictions hDc hgood
  exact ⟨f, phi, C, hM0, hphiCont, hphiRep, hnorm, hpoint, g, hgeq, hgcompact⟩


end HotSpots.Wing
