import HotSpots.Heat.Gradient.TwoPointBarrier
import HotSpots.Heat.Gradient.ConvexSublevelGeometry
import HotSpots.Heat.Gradient.StrictParabolicComparison
import HotSpots.Heat.Gradient.SpaceTimeDifferential

/-! The compact two-point maximum argument on a smooth convex sublevel.
Positive-time derivatives may come from a different classical realization on
each closed strip; only their values on the closed domain must agree. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open Set Filter Laplacian InnerProductSpace
open scoped Topology ContDiff

namespace HotSpots.ClassicalPDE

variable {d : ℕ}

/-- Smooth positive-time representatives, allowed to vary with the strip. -/
def TwoPointLocalRealizations (q : Space d → ℝ) (b : Space d → Space d) (c T : ℝ)
    (V : ℝ → Space d → ℝ) : Prop :=
  ∀ s : ℝ, 0 < s → s < T → ∃ F : ℝ × Space d → ℝ,
    (∀ t ∈ Icc s T, ∀ x, q x ≤ c → ContDiffAt ℝ 4 F (t, x)) ∧
    (∀ t ∈ Icc s T, ∀ x, q x < c →
      directional timeDirection F (t, x) = (Δ (spatialSlice F t)) x -
        inner ℝ (b x) (gradient (spatialSlice F t) x)) ∧
    (∀ t ∈ Icc s T, ∀ x, q x = c →
      inner ℝ (gradient (spatialSlice F t) x)
        (NormalCoordinates.unitNormal (gradient q x)) = 0) ∧
    (∀ t ∈ Icc s T, EqOn (spatialSlice F t) (V t) {x | q x ≤ c})

theorem unitDifference_normal_nonneg {q : Space d → ℝ} {c : ℝ}
    (hc : ConvexOn ℝ univ q) (hd : Differentiable ℝ q)
    {x y : Space d} (hx : q x = c) (hy : q y ≤ c) :
    0 ≤ inner ℝ (unitDifference x y)
      (NormalCoordinates.unitNormal (gradient q x)) := by
  have hs := ConvexExhaustion.supporting_gradient hc hd x y
  have hi : inner ℝ (gradient q x) (y - x) ≤ 0 := by linarith
  have hir : 0 ≤ inner ℝ (x - y) (gradient q x) := by
    rw [show x - y = -(y - x) by abel, inner_neg_left, real_inner_comm]
    exact neg_nonneg.mpr hi
  rw [unitDifference, NormalCoordinates.unitNormal, real_inner_smul_left,
    real_inner_smul_right]
  exact mul_nonneg (inv_nonneg.mpr (norm_nonneg _))
    (mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) hir)

theorem unitDifference_normal_nonpos {q : Space d → ℝ} {c : ℝ}
    (hc : ConvexOn ℝ univ q) (hd : Differentiable ℝ q)
    {x y : Space d} (hx : q x ≤ c) (hy : q y = c) :
    inner ℝ (unitDifference x y)
      (NormalCoordinates.unitNormal (gradient q y)) ≤ 0 := by
  have h := unitDifference_normal_nonneg hc hd hy hx
  rw [unitDifference_neg x y, inner_neg_left] at h
  exact neg_nonneg.mp h

theorem monotone_drift_unitDifference {b : Space d → Space d} {ρ : ℝ}
    {x y : Space d} (hxy : x ≠ y)
    (hmono : ρ * ‖x - y‖ ^ 2 ≤ inner ℝ (b x - b y) (x - y)) :
    ρ * ‖x - y‖ ≤ inner ℝ (b x - b y) (unitDifference x y) := by
  have hn : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  rw [unitDifference, real_inner_smul_right]
  calc
    ρ * ‖x - y‖ = ‖x - y‖⁻¹ * (ρ * ‖x - y‖ ^ 2) := by
      field_simp
    _ ≤ ‖x - y‖⁻¹ * inner ℝ (b x - b y) (x - y) :=
      mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr hn.le)

/-- The strict quadratic two-point barrier cannot have a positive maximum.
The smooth representative is required only on positive closed time strips. -/
theorem strict_twoPointBarrier_nonpos {q : Space d → ℝ} {b : Space d → Space d}
    {c T ρ L ε K R r : ℝ} {a : Space d} {V : ℝ → Space d → ℝ}
    (hq : ContDiff ℝ ∞ q) (hc : ConvexOn ℝ univ q)
    (hcompact : IsCompact {x | q x ≤ c})
    (hg : ∀ x, q x = c → gradient q x ≠ 0)
    (hr : 0 < r) (hinner : Metric.ball a r ⊆ {x | q x < c})
    (hR : 0 ≤ R) (houter : ∀ x, q x ≤ c → ‖x - a‖ ≤ R)
    (hK : 0 ≤ K) (hb : ∀ x, q x ≤ c → ‖b x‖ ≤ K)
    (hρ : 0 ≤ ρ) (hL : 0 ≤ L) (hε : 0 < ε) (hT : 0 ≤ T)
    (hmono : ∀ x y, q x < c → q y < c →
      ρ * ‖x - y‖ ^ 2 ≤ inner ℝ (b x - b y) (x - y))
    (hV : ContinuousOn (Function.uncurry V) (Icc 0 T ×ˢ {x | q x ≤ c}))
    (hstart : ∀ x y, q x ≤ c → q y ≤ c → V 0 x - V 0 y ≤ L * ‖x - y‖)
    (hlocal : TwoPointLocalRealizations q b c T V) :
    let C : ℝ := 4 * d + 4 * K * R + 1
    ∀ t ∈ Icc 0 T, ∀ x, q x ≤ c → ∀ y, q y ≤ c →
      twoPointBarrier V ρ L ε a C t x y ≤ 0 := by
  let C : ℝ := 4 * d + 4 * K * R + 1
  have hC : 0 < C := by
    dsimp only [C]
    positivity
  change ∀ t ∈ Icc 0 T, ∀ x, q x ≤ c → ∀ y, q y ≤ c →
    twoPointBarrier V ρ L ε a C t x y ≤ 0
  intro t ht x hx y hy
  by_contra! hfail
  let Ω : Set (ℝ × (Space d × Space d)) :=
    Icc 0 T ×ˢ ({z | q z ≤ c} ×ˢ {z | q z ≤ c})
  let Z : ℝ × (Space d × Space d) → ℝ := fun p =>
    twoPointBarrier V ρ L ε a C p.1 p.2.1 p.2.2
  have hΩ : IsCompact Ω := isCompact_Icc.prod (hcompact.prod hcompact)
  have hΩne : Ω.Nonempty := ⟨(t, (x, y)), ht, ⟨hx, hy⟩⟩
  have hZ : ContinuousOn Z Ω := by
    have hmapx : Continuous (fun p : ℝ × (Space d × Space d) => (p.1, p.2.1)) :=
      continuous_fst.prodMk (continuous_fst.comp continuous_snd)
    have hmapy : Continuous (fun p : ℝ × (Space d × Space d) => (p.1, p.2.2)) :=
      continuous_fst.prodMk (continuous_snd.comp continuous_snd)
    have hVx : ContinuousOn (fun p : ℝ × (Space d × Space d) => V p.1 p.2.1) Ω := by
      change ContinuousOn (Function.uncurry V ∘
        fun p : ℝ × (Space d × Space d) => (p.1, p.2.1)) Ω
      exact hV.comp hmapx.continuousOn
        (fun p hp => ⟨hp.1, hp.2.1⟩)
    have hVy : ContinuousOn (fun p : ℝ × (Space d × Space d) => V p.1 p.2.2) Ω := by
      change ContinuousOn (Function.uncurry V ∘
        fun p : ℝ × (Space d × Space d) => (p.1, p.2.2)) Ω
      exact hV.comp hmapy.continuousOn
        (fun p hp => ⟨hp.1, hp.2.2⟩)
    have hslope : Continuous (fun p : ℝ × (Space d × Space d) =>
        decayingSlope ρ L p.1 * ‖p.2.1 - p.2.2‖) := by
      unfold decayingSlope
      fun_prop
    have hradius : Continuous (fun p : ℝ × (Space d × Space d) =>
        ε * (radiusSquare a p.2.1 + radiusSquare a p.2.2 + C * p.1)) := by
      unfold radiusSquare
      fun_prop
    dsimp only [Z]
    exact ((hVx.sub hVy).sub hslope.continuousOn).sub hradius.continuousOn
  obtain ⟨p, hp, hm⟩ := hΩ.exists_isMaxOn hΩne hZ
  have hlarge : 0 < Z p := hfail.trans_le
    (hm (show (t, (x, y)) ∈ Ω from ⟨ht, ⟨hx, hy⟩⟩))
  have hp0 : p.1 ≠ 0 := by
    intro he
    have hs := hstart p.2.1 p.2.2 hp.2.1 hp.2.2
    have hra : 0 ≤ radiusSquare a p.2.1 := sq_nonneg _
    have hrb : 0 ≤ radiusSquare a p.2.2 := sq_nonneg _
    dsimp only [Z] at hlarge
    rw [he] at hlarge
    simp only [twoPointBarrier, decayingSlope, mul_zero, neg_zero, Real.exp_zero,
      mul_one, add_zero] at hlarge
    nlinarith
  have hpt : 0 < p.1 := lt_of_le_of_ne hp.1.1 (Ne.symm hp0)
  have hpT : p.1 ≤ T := hp.1.2
  have hxy : p.2.1 ≠ p.2.2 := by
    intro he
    have hra : 0 ≤ radiusSquare a p.2.1 := sq_nonneg _
    have hct : 0 ≤ C * p.1 := mul_nonneg hC.le hpt.le
    dsimp only [Z] at hlarge
    rw [he] at hlarge
    simp only [twoPointBarrier, sub_self, norm_zero, mul_zero, zero_sub] at hlarge
    have hrb : 0 ≤ radiusSquare a p.2.2 := sq_nonneg _
    have hsum : 0 ≤ radiusSquare a p.2.2 + radiusSquare a p.2.2 + C * p.1 := by
      nlinarith
    nlinarith [mul_nonneg hε.le hsum]
  let s : ℝ := p.1 / 2
  have hs : 0 < s := by dsimp only [s]; linarith
  have hsT : s < T := by dsimp only [s]; linarith
  obtain ⟨F, hFreg, hFpde, hFneu, hFeq⟩ := hlocal s hs hsT
  let G : ℝ → Space d → ℝ := fun τ z => spatialSlice F τ z
  have hpI : p.1 ∈ Icc s T := ⟨by dsimp only [s]; linarith, hpT⟩
  have hmF : ∀ τ ∈ Icc s T, ∀ z, q z ≤ c → ∀ w, q w ≤ c →
      twoPointBarrier G ρ L ε a C τ z w ≤
        twoPointBarrier G ρ L ε a C p.1 p.2.1 p.2.2 := by
    intro τ hτ z hz w hw
    have hτ0 : τ ∈ Icc 0 T := ⟨hs.le.trans hτ.1, hτ.2⟩
    have hh := hm (show (τ, (z, w)) ∈ Ω from ⟨hτ0, ⟨hz, hw⟩⟩)
    change Z (τ, (z, w)) ≤ Z p at hh
    have heτz := hFeq τ hτ hz
    have heτw := hFeq τ hτ hw
    have hepz := hFeq p.1 hpI hp.2.1
    have hepw := hFeq p.1 hpI hp.2.2
    dsimp only [Z] at hh
    change F (τ, z) = V τ z at heτz
    change F (τ, w) = V τ w at heτw
    change F (p.1, p.2.1) = V p.1 p.2.1 at hepz
    change F (p.1, p.2.2) = V p.1 p.2.2 at hepw
    simpa only [twoPointBarrier, G, spatialSlice, heτz, heτw, hepz, hepw] using hh
  have hFx4 := hFreg p.1 hpI p.2.1 hp.2.1
  have hFy4 := hFreg p.1 hpI p.2.2 hp.2.2
  have hFx2 : ContDiffAt ℝ 2 (G p.1) p.2.1 :=
    spatialSlice_contDiffAt (hFx4.of_le (by norm_num))
  have hFy2 : ContDiffAt ℝ 2 (G p.1) p.2.2 :=
    spatialSlice_contDiffAt (hFy4.of_le (by norm_num))
  have hFxDiff : DifferentiableAt ℝ (G p.1) p.2.1 :=
    hFx2.differentiableAt (by norm_num)
  have hFyDiff : DifferentiableAt ℝ (G p.1) p.2.2 :=
    hFy2.differentiableAt (by norm_num)
  have hxint : q p.2.1 < c := by
    by_contra hnlt
    have hxlevel : q p.2.1 = c := le_antisymm hp.2.1 (not_lt.mp hnlt)
    have hmaxx : ∀ z, q z < c →
        twoPointBarrier G ρ L ε a C p.1 z p.2.2 ≤
          twoPointBarrier G ρ L ε a C p.1 p.2.1 p.2.2 :=
      fun z hz => hmF p.1 hpI z hz.le p.2.2 hp.2.2
    have hnormal := ConvexExhaustion.boundary_max_normal_nonneg
      ((hq.differentiable (by simp)) p.2.1) hxlevel (hg p.2.1 hxlevel)
      (twoPointBarrier_differentiable_left hxy hFxDiff)
      hmaxx
    have hsupport := unitDifference_normal_nonneg hc (hq.differentiable (by simp))
      hxlevel hp.2.2
    have hradial := ConvexExhaustion.normal_inner_ball hc (hq.differentiable (by simp))
      hxlevel (hg p.2.1 hxlevel) hr hinner
    have hneu := hFneu p.1 hpI p.2.1 hxlevel
    have hell := decayingSlope_nonneg (ρ := ρ) (t := p.1) hL
    have hgrad := twoPointBarrier_gradient_left (ρ := ρ) (L := L) (ε := ε)
      (C := C) (a := a) hxy hFxDiff
    rw [hgrad, inner_sub_left, inner_sub_left, real_inner_smul_left,
      real_inner_smul_left, hneu] at hnormal
    nlinarith [mul_nonneg hell hsupport,
      mul_pos (mul_pos hε (by norm_num : (0 : ℝ) < 2)) (hr.trans_le hradial)]
  have hyint : q p.2.2 < c := by
    by_contra hnlt
    have hylevel : q p.2.2 = c := le_antisymm hp.2.2 (not_lt.mp hnlt)
    have hmaxy : ∀ z, q z < c →
        twoPointBarrier G ρ L ε a C p.1 p.2.1 z ≤
          twoPointBarrier G ρ L ε a C p.1 p.2.1 p.2.2 :=
      fun z hz => hmF p.1 hpI p.2.1 hp.2.1 z hz.le
    have hnormal := ConvexExhaustion.boundary_max_normal_nonneg
      ((hq.differentiable (by simp)) p.2.2) hylevel (hg p.2.2 hylevel)
      (twoPointBarrier_differentiable_right hxy hFyDiff)
      hmaxy
    have hsupport := unitDifference_normal_nonpos hc (hq.differentiable (by simp))
      hp.2.1 hylevel
    have hradial := ConvexExhaustion.normal_inner_ball hc (hq.differentiable (by simp))
      hylevel (hg p.2.2 hylevel) hr hinner
    have hneu := hFneu p.1 hpI p.2.2 hylevel
    have hell := decayingSlope_nonneg (ρ := ρ) (t := p.1) hL
    have hgrad := twoPointBarrier_gradient_right (ρ := ρ) (L := L) (ε := ε)
      (C := C) (a := a) hxy hFyDiff
    rw [hgrad, inner_sub_left, inner_add_left, inner_neg_left,
      real_inner_smul_left, real_inner_smul_left, hneu] at hnormal
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hell hsupport,
      mul_pos (mul_pos hε (by norm_num : (0 : ℝ) < 2)) (hr.trans_le hradial)]
  have hxnear : ∀ᶠ z in 𝓝 (0 : Space d), q (p.2.1 + z) < c := by
    have htend : Tendsto (fun z : Space d => q (p.2.1 + z)) (𝓝 0) (𝓝 (q p.2.1)) := by
      have hh : Continuous (fun z : Space d => q (p.2.1 + z)) :=
        hq.continuous.comp (continuous_const.add continuous_id)
      have hh0 : ContinuousAt (fun z : Space d => q (p.2.1 + z)) 0 := hh.continuousAt
      simpa only [ContinuousAt, add_zero] using hh0
    exact htend.eventually (Iio_mem_nhds hxint)
  have hynear : ∀ᶠ z in 𝓝 (0 : Space d), q (p.2.2 + z) < c := by
    have htend : Tendsto (fun z : Space d => q (p.2.2 + z)) (𝓝 0) (𝓝 (q p.2.2)) := by
      have hh : Continuous (fun z : Space d => q (p.2.2 + z)) :=
        hq.continuous.comp (continuous_const.add continuous_id)
      have hh0 : ContinuousAt (fun z : Space d => q (p.2.2 + z)) 0 := hh.continuousAt
      simpa only [ContinuousAt, add_zero] using hh0
    exact htend.eventually (Iio_mem_nhds hyint)
  have htrans : IsLocalMax
      (fun z => twoPointBarrier G ρ L ε a C p.1 (p.2.1 + z) (p.2.2 + z)) 0 := by
    filter_upwards [hxnear, hynear] with z hxz hyz
    simpa only [add_zero] using hmF p.1 hpI (p.2.1 + z) hxz.le
      (p.2.2 + z) hyz.le
  have hlap := maximum_laplacian_nonpos htrans
    (twoPointBarrier_simultaneous_contDiffAt hFx2 hFy2)
  rw [twoPointBarrier_simultaneous_laplacian hFx2 hFy2] at hlap
  have hxlocal : IsLocalMax
      (fun z => twoPointBarrier G ρ L ε a C p.1 z p.2.2) p.2.1 := by
    filter_upwards [hq.continuous.continuousAt.eventually (Iio_mem_nhds hxint)] with z hz
    exact hmF p.1 hpI z hz.le p.2.2 hp.2.2
  have hylocal : IsLocalMax
      (fun z => twoPointBarrier G ρ L ε a C p.1 p.2.1 z) p.2.2 := by
    filter_upwards [hq.continuous.continuousAt.eventually (Iio_mem_nhds hyint)] with z hz
    exact hmF p.1 hpI p.2.1 hp.2.1 z hz.le
  have hgradx0 := maximum_gradient_zero hxlocal
  have hgrady0 := maximum_gradient_zero hylocal
  rw [twoPointBarrier_gradient_left hxy hFxDiff] at hgradx0
  rw [twoPointBarrier_gradient_right hxy hFyDiff] at hgrady0
  have hgradx : gradient (G p.1) p.2.1 =
      decayingSlope ρ L p.1 • unitDifference p.2.1 p.2.2 +
        (ε * 2) • (p.2.1 - a) := by
    calc
      _ = gradient (G p.1) p.2.1 -
          (gradient (G p.1) p.2.1 -
            decayingSlope ρ L p.1 • unitDifference p.2.1 p.2.2 -
              (ε * 2) • (p.2.1 - a)) := by rw [hgradx0, sub_zero]
      _ = _ := by module
  have hgrady : gradient (G p.1) p.2.2 =
      decayingSlope ρ L p.1 • unitDifference p.2.1 p.2.2 -
        (ε * 2) • (p.2.2 - a) := by
    calc
      _ = gradient (G p.1) p.2.2 +
          (-gradient (G p.1) p.2.2 +
            decayingSlope ρ L p.1 • unitDifference p.2.1 p.2.2 -
              (ε * 2) • (p.2.2 - a)) := by rw [hgrady0, add_zero]
      _ = _ := by module
  have htimeDeriv := twoPointBarrier_time
    (F := G) (Ft := fun τ z => directional timeDirection F (τ, z))
    (ρ := ρ) (L := L) (ε := ε) (C := C) (a := a)
    (time_hasDerivAt (hFx4.differentiableAt (by norm_num)))
    (time_hasDerivAt (hFy4.differentiableAt (by norm_num)))
  have hleftSet : Icc s T ∈ 𝓝[<] p.1 := by
    have hsp : s < p.1 := by dsimp only [s]; linarith
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hsp), self_mem_nhdsWithin]
      with τ hτ hτlt
    exact ⟨hτ.le, hτlt.le.trans hpT⟩
  have htime : 0 ≤ directional timeDirection F (p.1, p.2.1) -
      directional timeDirection F (p.1, p.2.2) +
        ρ * decayingSlope ρ L p.1 * ‖p.2.1 - p.2.2‖ - ε * C := by
    apply ScalarExtremum.left_max_derivative_nonneg htimeDeriv.hasDerivWithinAt
    filter_upwards [hleftSet] with τ hτ
    exact hmF τ hτ p.2.1 hp.2.1 p.2.2 hp.2.2
  have hpdeX := hFpde p.1 hpI p.2.1 hxint
  have hpdeY := hFpde p.1 hpI p.2.2 hyint
  have hunit := monotone_drift_unitDifference hxy
    (hmono p.2.1 p.2.2 hxint hyint)
  have hell := decayingSlope_nonneg (ρ := ρ) (t := p.1) hL
  have hscaled := mul_le_mul_of_nonneg_left hunit hell
  have hix : -(K * R) ≤ inner ℝ (b p.2.1) (p.2.1 - a) :=
    neg_le_of_abs_le ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul (hb p.2.1 hp.2.1) (houter p.2.1 hp.2.1) (norm_nonneg _) hK))
  have hiy : -(K * R) ≤ inner ℝ (b p.2.2) (p.2.2 - a) :=
    neg_le_of_abs_le ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul (hb p.2.2 hp.2.2) (houter p.2.2 hp.2.2) (norm_nonneg _) hK))
  have hε2 : 0 ≤ ε * 2 := mul_nonneg hε.le (by norm_num)
  have hixs := mul_le_mul_of_nonneg_left hix hε2
  have hiys := mul_le_mul_of_nonneg_left hiy hε2
  rw [hpdeX, hpdeY, hgradx, hgrady, inner_add_right, inner_sub_right,
    real_inner_smul_right, real_inner_smul_right] at htime
  simp_rw [real_inner_smul_right] at htime
  rw [inner_sub_left] at hscaled
  dsimp only [G] at hlap
  dsimp only [C] at htime
  nlinarith

/-- Removing the strict quadratic term gives the sharp exponentially decaying
two-point modulus. -/
theorem twoPoint_contraction_of_local_realizations
    {q : Space d → ℝ} {b : Space d → Space d}
    {c T ρ L K R r : ℝ} {a : Space d} {V : ℝ → Space d → ℝ}
    (hq : ContDiff ℝ ∞ q) (hc : ConvexOn ℝ univ q)
    (hcompact : IsCompact {x | q x ≤ c})
    (hg : ∀ x, q x = c → gradient q x ≠ 0)
    (hr : 0 < r) (hinner : Metric.ball a r ⊆ {x | q x < c})
    (hR : 0 ≤ R) (houter : ∀ x, q x ≤ c → ‖x - a‖ ≤ R)
    (hK : 0 ≤ K) (hb : ∀ x, q x ≤ c → ‖b x‖ ≤ K)
    (hρ : 0 ≤ ρ) (hL : 0 ≤ L) (hT : 0 ≤ T)
    (hmono : ∀ x y, q x < c → q y < c →
      ρ * ‖x - y‖ ^ 2 ≤ inner ℝ (b x - b y) (x - y))
    (hV : ContinuousOn (Function.uncurry V) (Icc 0 T ×ˢ {x | q x ≤ c}))
    (hstart : ∀ x y, q x ≤ c → q y ≤ c → V 0 x - V 0 y ≤ L * ‖x - y‖)
    (hlocal : TwoPointLocalRealizations q b c T V) :
    ∀ t ∈ Icc 0 T, ∀ x, q x ≤ c → ∀ y, q y ≤ c →
      V t x - V t y ≤ decayingSlope ρ L t * ‖x - y‖ := by
  let C : ℝ := 4 * d + 4 * K * R + 1
  intro t ht x hx y hy
  have heps : ∀ ε : ℝ, 0 < ε → twoPointBarrier V ρ L ε a C t x y ≤ 0 := by
    intro ε hε
    exact strict_twoPointBarrier_nonpos hq hc hcompact hg hr hinner hR houter
      hK hb hρ hL hε hT hmono hV hstart hlocal t ht x hx y hy
  have hzero : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hlimit : Tendsto (fun ε : ℝ => twoPointBarrier V ρ L ε a C t x y)
      (𝓝[>] 0) (𝓝 (V t x - V t y - decayingSlope ρ L t * ‖x - y‖)) := by
    simpa only [twoPointBarrier, zero_mul, sub_zero] using
      (tendsto_const_nhds.sub
        (hzero.mul_const (radiusSquare a x + radiusSquare a y + C * t)))
  have hnonpos : V t x - V t y - decayingSlope ρ L t * ‖x - y‖ ≤ 0 := by
    apply le_of_tendsto hlimit
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact heps ε hε
  linarith

end HotSpots.ClassicalPDE
