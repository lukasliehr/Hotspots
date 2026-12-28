import HotSpots.Barrel.HeatLift.PolynomialBarrelFixedPullback
import HotSpots.Barrel.HeatLift.OrdinaryNeumannHeatLift

/-! The ordinary Neumann heat on the fixed polynomial-barrel pullback,
including the uniform time-composition limit and removal of a positive heat
shift. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open MeasureTheory Set Filter Metric
open scoped Topology NNReal ENNReal

namespace HotSpots.Barrel.PolynomialBase
open WeightedSobolev

variable {k : ℕ} {D : Set (Space k)} (B : PolynomialBase D)
  [CompactSpace (closure D)] [IsFiniteMeasure (volume.restrict D)]

local notation "W0" => OrdinaryNeumann.weight D

/-- The actual ordinary continuous Neumann semigroup on the base. -/
def baseHeat (t : ℝ≥0) (phi : C(closure D, ℝ)) : C(closure D, ℝ) :=
  continuousNeumannHeat W0 B.dimension B.domain.2.1 B.domain.2.2.1
    B.domain.2.2.2 B.domain.1 (OrdinaryNeumann.zero_lipschitz D)
    (OrdinaryNeumann.zero_convex (D := D) B.domain) (OrdinaryNeumann.zero_density D) t phi

/-- Heat at a nonnegative real time, extended harmlessly outside the base
closure. -/
def heatProfile (lam : ℝ) (phi : C(closure D, ℝ))
    (z : ℝ × Space k) : ℝ :=
  Real.exp (lam * z.1) *
    closureExtend (baseHeat B (Real.toNNReal z.1) phi) z.2

/-- The same profile with an additional strictly positive heat shift, while
retaining the original exponential factor. -/
def shiftedHeatProfile (lam eps : ℝ) (phi : C(closure D, ℝ))
    (z : ℝ × Space k) : ℝ :=
  Real.exp (lam * z.1) *
    closureExtend (baseHeat B (Real.toNNReal (z.1 + eps)) phi) z.2

theorem heatProfile_continuousOn {T : ℝ} (hT : 0 ≤ T) (lam : ℝ)
    (phi : C(closure D, ℝ)) :
    ContinuousOn (heatProfile B lam phi) (Icc 0 T ×ˢ closure D) := by
  have hvalue : ContinuousOn (fun z : ℝ × Space k =>
      closureExtend (baseHeat B (Real.toNNReal z.1) phi) z.2)
      (Icc 0 T ×ˢ closure D) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have ht : Continuous (fun z : (Icc 0 T ×ˢ closure D) =>
        Real.toNNReal z.1.1) :=
      continuous_real_toNNReal.comp (continuous_fst.comp continuous_subtype_val)
    have hx : Continuous (fun z : (Icc 0 T ×ˢ closure D) =>
        (⟨z.1.2, z.2.2⟩ : closure D)) :=
      (continuous_snd.comp continuous_subtype_val).subtype_mk _
    have hjoint := continuousNeumannHeat_joint W0 B.dimension B.domain.2.1
      B.domain.2.2.1 B.domain.2.2.2 B.domain.1
      (OrdinaryNeumann.zero_lipschitz D) (OrdinaryNeumann.zero_convex (D := D) B.domain)
      (OrdinaryNeumann.zero_density D) phi
    have hcomp := hjoint.comp (ht.prodMk hx)
    convert hcomp using 1
    funext z
    change closureExtend (baseHeat B (Real.toNNReal z.1.1) phi) z.1.2 = _
    exact closureExtend_apply _ z.2.2
  have hexp : ContinuousOn (fun z : ℝ × Space k => Real.exp (lam * z.1))
      (Icc 0 T ×ˢ closure D) := by fun_prop
  exact hexp.mul hvalue

theorem shiftedHeatProfile_continuousOn {T eps : ℝ} (hT : 0 ≤ T)
    (lam : ℝ) (phi : C(closure D, ℝ)) :
    ContinuousOn (shiftedHeatProfile B lam eps phi) (Icc 0 T ×ˢ closure D) := by
  have hvalue : ContinuousOn (fun z : ℝ × Space k =>
      closureExtend (baseHeat B (Real.toNNReal (z.1 + eps)) phi) z.2)
      (Icc 0 T ×ˢ closure D) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have ht : Continuous (fun z : (Icc 0 T ×ˢ closure D) =>
        Real.toNNReal (z.1.1 + eps)) :=
      continuous_real_toNNReal.comp
        ((continuous_fst.comp continuous_subtype_val).add continuous_const)
    have hx : Continuous (fun z : (Icc 0 T ×ˢ closure D) =>
        (⟨z.1.2, z.2.2⟩ : closure D)) :=
      (continuous_snd.comp continuous_subtype_val).subtype_mk _
    have hjoint := continuousNeumannHeat_joint W0 B.dimension B.domain.2.1
      B.domain.2.2.1 B.domain.2.2.2 B.domain.1
      (OrdinaryNeumann.zero_lipschitz D) (OrdinaryNeumann.zero_convex (D := D) B.domain)
      (OrdinaryNeumann.zero_density D) phi
    have hcomp := hjoint.comp (ht.prodMk hx)
    convert hcomp using 1
    funext z
    change closureExtend (baseHeat B (Real.toNNReal (z.1.1 + eps)) phi) z.1.2 = _
    exact closureExtend_apply _ z.2.2
  have hexp : ContinuousOn (fun z : ℝ × Space k => Real.exp (lam * z.1))
      (Icc 0 T ×ˢ closure D) := by fun_prop
  exact hexp.mul hvalue

/-- Compose the ordinary heat profile with a varying nonnegative time on the
fixed pullback. -/
def pullbackHeat (lam : ℝ) (phi : C(closure D, ℝ))
    (tau : Space k × ℝ → ℝ) (z : Space k × ℝ) : ℝ :=
  heatProfile B lam phi (tau z, z.1)

def shiftedPullbackHeat (lam eps : ℝ) (phi : C(closure D, ℝ))
    (tau : Space k × ℝ → ℝ) (z : Space k × ℝ) : ℝ :=
  shiftedHeatProfile B lam eps phi (tau z, z.1)

theorem pullbackHeat_continuousOn {T : ℝ} (hT : 0 ≤ T) (lam : ℝ)
    (phi : C(closure D, ℝ)) {tau : Space k × ℝ → ℝ}
    (htau : ContinuousOn tau (fixedPullback B))
    (hrange : ∀ z ∈ fixedPullback B, tau z ∈ Icc 0 T) :
    ContinuousOn (pullbackHeat B lam phi tau) (fixedPullback B) := by
  exact (heatProfile_continuousOn B hT lam phi).comp
    (htau.prodMk continuousOn_fst) (fun z hz => ⟨hrange z hz, hz.1⟩)

theorem shiftedPullbackHeat_continuousOn {T eps : ℝ} (hT : 0 ≤ T)
    (lam : ℝ) (phi : C(closure D, ℝ)) {tau : Space k × ℝ → ℝ}
    (htau : ContinuousOn tau (fixedPullback B))
    (hrange : ∀ z ∈ fixedPullback B, tau z ∈ Icc 0 T) :
    ContinuousOn (shiftedPullbackHeat B lam eps phi tau) (fixedPullback B) := by
  exact (shiftedHeatProfile_continuousOn B hT lam phi).comp
    (htau.prodMk continuousOn_fst) (fun z hz => ⟨hrange z hz, hz.1⟩)

/-- Uniformly convergent nonnegative times may be inserted into the ordinary
heat profile uniformly on the compact fixed pullback. -/
theorem pullbackHeat_tendsto_uniformly {T : ℝ} (hT : 0 ≤ T) (lam : ℝ)
    (phi : C(closure D, ℝ)) {tau : ℕ → Space k × ℝ → ℝ}
    {tauLimit : Space k × ℝ → ℝ}
    (hrange : ∀ n z, z ∈ fixedPullback B → tau n z ∈ Icc 0 T)
    (hlimitRange : ∀ z ∈ fixedPullback B, tauLimit z ∈ Icc 0 T)
    (htendsto : TendstoUniformlyOn tau tauLimit atTop (fixedPullback B)) :
    TendstoUniformlyOn (fun n => pullbackHeat B lam phi (tau n))
      (pullbackHeat B lam phi tauLimit) atTop (fixedPullback B) := by
  have hcompact : IsCompact (Icc (0 : ℝ) T ×ˢ closure D) :=
    isCompact_Icc.prod B.domain.2.2.1.isCompact_closure
  have huc := hcompact.uniformContinuousOn_of_continuous
    (heatProfile_continuousOn B hT lam phi)
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  obtain ⟨δ, hδ, hmod⟩ := Metric.uniformContinuousOn_iff.mp huc ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp htendsto δ hδ] with n hn
  intro z hz
  rw [dist_comm]
  apply hmod (tau n z, z.1) ⟨hrange n z hz, hz.1⟩
    (tauLimit z, z.1) ⟨hlimitRange z hz, hz.1⟩
  rw [Prod.dist_eq, dist_self, max_lt_iff]
  exact ⟨by simpa only [dist_comm] using hn z hz, hδ⟩

theorem shiftedPullbackHeat_tendsto_uniformly {T eps : ℝ} (hT : 0 ≤ T)
    (lam : ℝ) (phi : C(closure D, ℝ)) {tau : ℕ → Space k × ℝ → ℝ}
    {tauLimit : Space k × ℝ → ℝ}
    (hrange : ∀ n z, z ∈ fixedPullback B → tau n z ∈ Icc 0 T)
    (hlimitRange : ∀ z ∈ fixedPullback B, tauLimit z ∈ Icc 0 T)
    (htendsto : TendstoUniformlyOn tau tauLimit atTop (fixedPullback B)) :
    TendstoUniformlyOn (fun n => shiftedPullbackHeat B lam eps phi (tau n))
      (shiftedPullbackHeat B lam eps phi tauLimit) atTop (fixedPullback B) := by
  have hcompact : IsCompact (Icc (0 : ℝ) T ×ˢ closure D) :=
    isCompact_Icc.prod B.domain.2.2.1.isCompact_closure
  have huc := hcompact.uniformContinuousOn_of_continuous
    (shiftedHeatProfile_continuousOn (eps := eps) B hT lam phi)
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  obtain ⟨δ, hδ, hmod⟩ := Metric.uniformContinuousOn_iff.mp huc ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp htendsto δ hδ] with n hn
  intro z hz
  rw [dist_comm]
  apply hmod (tau n z, z.1) ⟨hrange n z hz, hz.1⟩
    (tauLimit z, z.1) ⟨hlimitRange z hz, hz.1⟩
  rw [Prod.dist_eq, dist_self, max_lt_iff]
  exact ⟨by simpa only [dist_comm] using hn z hz, hδ⟩

theorem shiftedPullbackHeat_remove_shift {T c lam eps : ℝ}
    (hT : 0 ≤ T) (hlam : 0 ≤ lam) (hlamc : lam ≤ c) (heps : 0 ≤ eps)
    (phi : C(closure D, ℝ)) {tau : Space k × ℝ → ℝ}
    (hrange : ∀ z ∈ fixedPullback B, tau z ∈ Icc 0 T) :
    ∀ z ∈ fixedPullback B,
      |shiftedPullbackHeat B lam eps phi tau z -
        pullbackHeat B lam phi tau z| ≤
      Real.exp (c * T) * ‖baseHeat B ⟨eps, heps⟩ phi - phi‖ := by
  intro z hz
  let t : ℝ≥0 := ⟨tau z, (hrange z hz).1⟩
  let e : ℝ≥0 := ⟨eps, heps⟩
  have ht : (t : ℝ) = tau z := rfl
  have he : (e : ℝ) = eps := rfl
  have hte : Real.toNNReal (tau z + eps) = t + e := by
    apply NNReal.eq
    calc
      (↑(Real.toNNReal (tau z + eps)) : ℝ) = tau z + eps :=
        Real.coe_toNNReal (tau z + eps) (add_nonneg (hrange z hz).1 heps)
      _ = (↑(t + e) : ℝ) := by rw [NNReal.coe_add, ht, he]
  have ht' : Real.toNNReal (tau z) = t := by
    apply NNReal.eq
    calc
      (↑(Real.toNNReal (tau z)) : ℝ) = tau z :=
        Real.coe_toNNReal (tau z) (hrange z hz).1
      _ = (t : ℝ) := ht.symm
  have hsemigroup : baseHeat B (t + e) phi = baseHeat B t (baseHeat B e phi) :=
    continuousNeumannHeat_semigroup W0 B.dimension B.domain.2.1 B.domain.2.2.1
      B.domain.2.2.2 B.domain.1 (OrdinaryNeumann.zero_lipschitz D)
      (OrdinaryNeumann.zero_convex (D := D) B.domain) (OrdinaryNeumann.zero_density D) t e phi
  have hvalue :
      |closureExtend (baseHeat B (t + e) phi) z.1 -
          closureExtend (baseHeat B t phi) z.1| ≤
        ‖baseHeat B e phi - phi‖ := by
    dsimp only [fixedPullback] at hz
    rw [closureExtend_apply _ hz.1, closureExtend_apply _ hz.1, hsemigroup]
    calc
      |(baseHeat B t (baseHeat B e phi)) ⟨z.1, hz.1⟩ -
          (baseHeat B t phi) ⟨z.1, hz.1⟩| =
          ‖(baseHeat B t (baseHeat B e phi) - baseHeat B t phi) ⟨z.1, hz.1⟩‖ := by
            simp only [ContinuousMap.sub_apply, Real.norm_eq_abs]
      _ ≤ ‖baseHeat B t (baseHeat B e phi) - baseHeat B t phi‖ :=
        (baseHeat B t (baseHeat B e phi) - baseHeat B t phi).norm_coe_le_norm _
      _ = ‖baseHeat B t (baseHeat B e phi - phi)‖ := by
        have hmap : baseHeat B t (baseHeat B e phi - phi) =
            baseHeat B t (baseHeat B e phi) - baseHeat B t phi := by
          dsimp only [baseHeat]
          exact map_sub _ _ _
        exact congrArg norm hmap.symm
      _ ≤ ‖baseHeat B e phi - phi‖ :=
        continuousNeumannHeat_norm_le W0 B.dimension B.domain.2.1 B.domain.2.2.1
          B.domain.2.2.2 B.domain.1 (OrdinaryNeumann.zero_lipschitz D)
          (OrdinaryNeumann.zero_convex (D := D) B.domain) (OrdinaryNeumann.zero_density D) t _
  have hexp : Real.exp (lam * tau z) ≤ Real.exp (c * T) := by
    apply Real.exp_le_exp.mpr
    calc
      lam * tau z ≤ c * tau z := mul_le_mul_of_nonneg_right hlamc (hrange z hz).1
      _ ≤ c * T := mul_le_mul_of_nonneg_left (hrange z hz).2 (hlam.trans hlamc)
  dsimp only [shiftedPullbackHeat, pullbackHeat, shiftedHeatProfile, heatProfile]
  rw [hte, ht', ← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul hexp hvalue (abs_nonneg _) (Real.exp_pos _).le

end HotSpots.Barrel.PolynomialBase
