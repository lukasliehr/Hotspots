import HotSpots.Heat.Gradient.TwoPointMaximum
import HotSpots.Regularity.SmoothHeat.ActualNeumannFiniteRealization
import HotSpots.Heat.Continuity.NeumannContinuousDischarge
import HotSpots.Heat.Gradient.GradientMonotoneConvex

/-! Sharp two-point contraction for the actual continuous Neumann heat,
assuming the standard continuous-semigroup hypotheses on the potential. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open MeasureTheory Set Filter Laplacian
open scoped Topology ContDiff NNReal

namespace HotSpots.WeightedSobolev

open ClassicalPDE

variable {n : ℕ} {q U : Space (n + 1) → ℝ} {c ρ : ℝ}

theorem actual_neumann_twoPoint_contraction_global
    (hq : ContDiff ℝ ∞ q) (hqc : ConvexOn ℝ univ q)
    (hbD : Bornology.IsBounded {x | q x < c})
    (hnD : ({x | q x < c} : Set (Space (n + 1))).Nonempty)
    (hg : ∀ x, q x = c → gradient q x ≠ 0)
    (hU : ContDiff ℝ ∞ U)
    (W : Weight {x | q x < c})
    (hdensity : (fun x => (W.density x : ℝ)) =ᵐ[volume.restrict {x | q x < c}]
      (fun x => Real.exp (-U x)))
    {LU : ℝ≥0} (hUL : LipschitzOnWith LU U {x | q x < c})
    (hUc : ConvexOn ℝ {x | q x < c} U)
    (hρ : 0 ≤ ρ)
    (hmono : ∀ x y, q x < c → q y < c →
      ρ * ‖x - y‖ ^ 2 ≤ inner ℝ (gradient U x - gradient U y) (x - y))
    {L : ℝ≥0} (f : C(closure {x | q x < c}, ℝ)) (hf : LipschitzWith L f)
    (t : ℝ≥0) :
    letI : CompactSpace (closure {x | q x < c}) :=
      isCompact_iff_compactSpace.mp hbD.isCompact_closure
    letI : IsFiniteMeasure (volume.restrict {x | q x < c}) :=
      ⟨by simpa using hbD.measure_lt_top (μ := volume)⟩
    LipschitzWith
      ⟨decayingSlope ρ (L : ℝ) t, decayingSlope_nonneg L.coe_nonneg⟩
      (continuousNeumannHeat W (by omega)
        (isOpen_lt hq.continuous continuous_const) hbD
        (by simpa only [mem_univ, true_and] using hqc.convex_lt c) hnD
        hUL hUc hdensity t f) := by
  let D : Set (Space (n + 1)) := {x | q x < c}
  have ho : IsOpen D := isOpen_lt hq.continuous continuous_const
  have hcD : Convex ℝ D := by
    simpa only [D, mem_univ, true_and] using hqc.convex_lt c
  letI : CompactSpace (closure D) :=
    isCompact_iff_compactSpace.mp hbD.isCompact_closure
  letI : IsFiniteMeasure (volume.restrict D) :=
    ⟨by simpa [D] using hbD.measure_lt_top (μ := volume)⟩
  let T := continuousNeumannHeat W (by omega) ho hbD hcD hnD hUL hUc hdensity
  let V : ℝ → Space (n + 1) → ℝ := fun τ x =>
    closureExtend (T (Real.toNNReal τ) f) x
  obtain ⟨a, ha, r, R, hr, hR, hinner, houterBall⟩ :=
    ConvexDomain.exists_inner_outer_balls ho hbD hnD
  have hcl := ConvexExhaustion.sublevel_closure_of_point hq.continuous hqc ha
  have hcompact : IsCompact {x | q x ≤ c} := hcl ▸ hbD.isCompact_closure
  obtain ⟨K, hKbound⟩ := compact_gradient_bound hcompact
    ⟨a, (show q a < c from ha).le⟩ isOpen_univ hU.contDiffOn (subset_univ _)
  have hK : 0 ≤ K := by
    exact (norm_nonneg (gradient U a)).trans (hKbound a (show q a ≤ c from ha.le))
  have houter : ∀ x, q x ≤ c → ‖x - a‖ ≤ R := by
    intro x hx
    have hxcl : x ∈ closure D := by
      change x ∈ closure {x | q x < c}
      rw [hcl]
      exact hx
    simpa only [Metric.mem_closedBall, dist_eq_norm] using houterBall hxcl
  have hV : ContinuousOn (Function.uncurry V)
      (Icc 0 (t : ℝ) ×ˢ {x | q x ≤ c}) := by
    rw [← hcl]
    apply continuousOn_iff_continuous_domRestrict.mpr
    have htmap : Continuous (fun z : (Icc 0 (t : ℝ) ×ˢ closure D) =>
        Real.toNNReal z.1.1) :=
      continuous_real_toNNReal.comp (continuous_fst.comp continuous_subtype_val)
    have hxmap : Continuous (fun z : (Icc 0 (t : ℝ) ×ˢ closure D) =>
        (⟨z.1.2, z.2.2⟩ : closure D)) :=
      (continuous_snd.comp continuous_subtype_val).subtype_mk _
    have hjoint := continuousNeumannHeat_joint W (by omega) ho hbD hcD hnD
      hUL hUc hdensity f
    have hcomp := hjoint.comp (htmap.prodMk hxmap)
    convert hcomp using 1
    funext z
    change closureExtend (T (Real.toNNReal z.1.1) f) z.1.2 = _
    exact closureExtend_apply _ z.2.2
  have hzero := continuousNeumannHeat_zero W (by omega) ho hbD hcD hnD
    hUL hUc hdensity
  have hstart : ∀ x y, q x ≤ c → q y ≤ c →
      V 0 x - V 0 y ≤ (L : ℝ) * ‖x - y‖ := by
    intro x y hx hy
    have hxcl : x ∈ closure D := by
      change x ∈ closure {x | q x < c}
      rw [hcl]
      exact hx
    have hycl : y ∈ closure D := by
      change y ∈ closure {x | q x < c}
      rw [hcl]
      exact hy
    have hdist := hf.dist_le_mul (⟨x, hxcl⟩ : closure D) ⟨y, hycl⟩
    have hdiff : f ⟨x, hxcl⟩ - f ⟨y, hycl⟩ ≤ (L : ℝ) * ‖x - y‖ := by
      apply (le_abs_self _).trans
      change |f ⟨x, hxcl⟩ - f ⟨y, hycl⟩| ≤ (L : ℝ) * ‖x - y‖ at hdist
      exact hdist
    dsimp only [V]
    rw [closureExtend_apply _ hxcl, closureExtend_apply _ hycl]
    simp only [Real.toNNReal_zero, T, hzero, ContinuousLinearMap.id_apply]
    exact hdiff
  have hreal := actual_neumann_finite_realization hq hqc hbD hnD hg hU W hdensity
    (closureInput W ho hbD f)
  have hlocal : TwoPointLocalRealizations q (gradient U) c (t : ℝ) V := by
    intro s hs hst
    obtain ⟨J, F, hJ, hJpos, hIJ, hF⟩ := hreal s t hs hst
    refine ⟨F, ?_, ?_, ?_, ?_⟩
    · intro τ hτ x hx
      exact hF.regular τ (hIJ hτ) x hx
    · intro τ hτ x hx
      exact hF.heat τ (hIJ hτ) x hx
    · intro τ hτ x hx
      exact hF.neumann τ (hIJ hτ) x hx
    · intro τ hτ
      have hτ0 : 0 ≤ τ := hs.le.trans hτ.1
      let τn : ℝ≥0 := ⟨τ, hτ0⟩
      have hτJ : (τn : ℝ) ∈ J := hIJ hτ
      have hrep := hF.represents τn hτJ
      have hinput := continuousNeumannHeat_input W (by omega) ho hbD hcD hnD
        hUL hUc hdensity τn f
      have hclosure := closureInputValue_ae W ho hbD (T τn f)
      change closureInput W ho hbD (T τn f) =ᵐ[W.measure]
        closureExtend (T τn f) at hclosure
      change closureInput W ho hbD (T τn f) =
        neumannHeat W (by omega) ho hbD hcD hnD τn (closureInput W ho hbD f) at hinput
      rw [hinput] at hclosure
      have haeW : spatialSlice F τ =ᵐ[W.measure] closureExtend (T τn f) :=
        hrep.symm.trans hclosure
      have hcontF := hF.continuous_slice hcl hτJ
      have heq := DomainBasics.continuous_representatives_agree ho hcontF
        (closureExtend_continuousOn _) (W.ae_iff.mp haeW)
      intro x hx
      have hxcl : x ∈ closure D := by simpa only [D, hcl] using hx
      have he := heq hxcl
      have htime : Real.toNNReal τ = τn := by
        ext
        simp only [Real.coe_toNNReal _ hτ0, τn]
        rfl
      dsimp only [V]
      rw [htime]
      exact he
  have hR0 : 0 ≤ R := hr.le.trans hR
  have htwo := twoPoint_contraction_of_local_realizations hq hqc hcompact hg hr
    hinner hR0 houter hK hKbound hρ L.coe_nonneg t.coe_nonneg hmono hV hstart hlocal
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have hx : q x.1 ≤ c := by
    have hx' : x.1 ∈ {z | q z ≤ c} := by rw [← hcl]; exact x.2
    exact hx'
  have hy : q y.1 ≤ c := by
    have hy' : y.1 ∈ {z | q z ≤ c} := by rw [← hcl]; exact y.2
    exact hy'
  have hxy := htwo t ⟨t.coe_nonneg, le_rfl⟩ x.1 hx y.1 hy
  have hyx := htwo t ⟨t.coe_nonneg, le_rfl⟩ y.1 hy x.1 hx
  dsimp only [V] at hxy hyx
  rw [Real.toNNReal_of_nonneg t.coe_nonneg, closureExtend_apply _ x.2,
    closureExtend_apply _ y.2] at hxy hyx
  change T t f x - T t f y ≤
    (decayingSlope ρ (L : ℝ) t) * ‖x.1 - y.1‖ at hxy
  change T t f y - T t f x ≤
    (decayingSlope ρ (L : ℝ) t) * ‖y.1 - x.1‖ at hyx
  rw [norm_sub_rev] at hyx
  change |T t f x - T t f y| ≤
    (decayingSlope ρ (L : ℝ) t) * ‖x.1 - y.1‖
  rw [abs_sub_le_iff]
  exact ⟨hxy, hyx⟩

/-- The exact local-potential form of the two-point contraction theorem.
The conclusion identifies a Lipschitz continuous representative of the
actual variational Neumann heat, so it is independent of the auxiliary
global extension used in the proof. -/
theorem actual_neumann_twoPoint_contraction
    (hq : ContDiff ℝ ∞ q) (hqc : ConvexOn ℝ univ q)
    (hbD : Bornology.IsBounded {x | q x < c})
    (hnD : ({x | q x < c} : Set (Space (n + 1))).Nonempty)
    (hg : ∀ x, q x = c → gradient q x ≠ 0)
    {O : Set (Space (n + 1))} (hO : IsOpen O)
    (hDO : closure {x | q x < c} ⊆ O)
    (hU : ContDiffOn ℝ ∞ U O)
    (W : Weight {x | q x < c})
    (hdensity : (fun x => (W.density x : ℝ)) =ᵐ[volume.restrict {x | q x < c}]
      (fun x => Real.exp (-U x)))
    (hρ : 0 ≤ ρ)
    (hmono : ∀ x y, q x < c → q y < c →
      ρ * ‖x - y‖ ^ 2 ≤ inner ℝ (gradient U x - gradient U y) (x - y))
    {L : ℝ≥0} (f : C(closure {x | q x < c}, ℝ)) (hf : LipschitzWith L f)
    (t : ℝ≥0) :
    letI : CompactSpace (closure {x | q x < c}) :=
      isCompact_iff_compactSpace.mp hbD.isCompact_closure
    letI : IsFiniteMeasure (volume.restrict {x | q x < c}) :=
      ⟨by simpa using hbD.measure_lt_top (μ := volume)⟩
    ∃ F : C(closure {x | q x < c}, ℝ),
      closureInput W (isOpen_lt hq.continuous continuous_const) hbD F =
        neumannHeat W (by omega) (isOpen_lt hq.continuous continuous_const) hbD
          (by simpa only [mem_univ, true_and] using hqc.convex_lt c) hnD t
          (closureInput W (isOpen_lt hq.continuous continuous_const) hbD f) ∧
      LipschitzWith
        ⟨decayingSlope ρ (L : ℝ) t, decayingSlope_nonneg L.coe_nonneg⟩ F := by
  let D : Set (Space (n + 1)) := {x | q x < c}
  have ho : IsOpen D := isOpen_lt hq.continuous continuous_const
  have hcD : Convex ℝ D := by
    simpa only [D, mem_univ, true_and] using hqc.convex_lt c
  letI : CompactSpace (closure D) :=
    isCompact_iff_compactSpace.mp hbD.isCompact_closure
  letI : IsFiniteMeasure (volume.restrict D) :=
    ⟨by simpa [D] using hbD.measure_lt_top (μ := volume)⟩
  obtain ⟨V, hV, hVU, hgrad⟩ :=
    local_potential_extension ho hbD hO (by simpa only [D] using hDO) hU
  have hmonoV : ∀ x ∈ D, ∀ y ∈ D,
      ρ * ‖x - y‖ ^ 2 ≤ inner ℝ (gradient V x - gradient V y) (x - y) := by
    intro x hx y hy
    rw [hgrad hx, hgrad hy]
    exact hmono x y hx hy
  have hVc : ConvexOn ℝ D V :=
    convexOn_of_gradient_monotone hcD hV fun x hx y hy =>
      (mul_nonneg hρ (sq_nonneg ‖x - y‖)).trans (hmonoV x hx y hy)
  obtain ⟨LV, hLVcl⟩ : ∃ LV : ℝ≥0, LipschitzOnWith LV V (closure D) :=
    hV.contDiffOn.exists_lipschitzOnWith (by simp) hcD.closure hbD.isCompact_closure
  have hLV : LipschitzOnWith LV V D := hLVcl.mono subset_closure
  have hdensityV : (fun x => (W.density x : ℝ)) =ᵐ[volume.restrict D]
      (fun x => Real.exp (-V x)) := by
    filter_upwards [hdensity, ae_restrict_mem ho.measurableSet] with x hx hxD
    rw [hx, hVU (subset_closure hxD)]
  let F : C(closure D, ℝ) :=
    continuousNeumannHeat W (by omega) ho hbD hcD hnD hLV hVc hdensityV t f
  refine ⟨F, ?_, ?_⟩
  · exact continuousNeumannHeat_input W (by omega) ho hbD hcD hnD
      hLV hVc hdensityV t f
  · exact actual_neumann_twoPoint_contraction_global hq hqc hbD hnD hg hV W
      hdensityV hLV hVc hρ (fun x y hx hy => hmonoV x hx y hy) f hf t

end HotSpots.WeightedSobolev
