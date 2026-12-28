import HotSpots.Heat.Comparison.ClassicalHeatVariance
import HotSpots.Heat.Comparison.NeumannRealizationContinuous
import HotSpots.Heat.Gradient.ActualNeumannTwoPoint
import HotSpots.Heat.Comparison.PositiveHeatVariance

/-! The sharp pointwise variance estimate for the actual continuous heat
on a bounded smooth convex regular sublevel with a smooth convex potential. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
open MeasureTheory Set Filter Laplacian
open scoped Topology ContDiff NNReal

namespace HotSpots.WeightedSobolev
open ClassicalPDE
variable {n : ℕ} {q U : Space (n + 1) → ℝ} {c : ℝ}

theorem actual_neumann_variance
    (hq : ContDiff ℝ ∞ q) (hqc : ConvexOn ℝ univ q)
    (hb : Bornology.IsBounded {x | q x < c})
    (hn : ({x | q x < c} : Set (Space (n + 1))).Nonempty)
    (hg : ∀ x, q x = c → gradient q x ≠ 0)
    (hU : ContDiff ℝ ∞ U) (hUcGlobal : ConvexOn ℝ univ U)
    (W : Weight {x | q x < c})
    (hw : (fun x => (W.density x : ℝ)) =ᵐ[volume.restrict {x | q x < c}]
      (fun x => Real.exp (-U x)))
    {LU : ℝ≥0} (hUL : LipschitzOnWith LU U {x | q x < c})
    (hUc : ConvexOn ℝ {x | q x < c} U)
    {L : ℝ≥0} (f : C(closure {x | q x < c}, ℝ)) (hf : LipschitzWith L f)
    (t : ℝ≥0) :
    letI : CompactSpace (closure {x | q x < c}) :=
      isCompact_iff_compactSpace.mp hb.isCompact_closure
    letI : IsFiniteMeasure (volume.restrict {x | q x < c}) :=
      ⟨by simpa using hb.measure_lt_top (μ := volume)⟩
    let T := continuousNeumannHeat W (by omega)
      (isOpen_lt hq.continuous continuous_const) hb
      (by simpa only [mem_univ, true_and] using hqc.convex_lt c) hn hUL hUc hw
    ∀ x, 0 ≤ T t (f ^ 2) x - (T t f x) ^ 2 ∧
      T t (f ^ 2) x - (T t f x) ^ 2 ≤ 2 * (t : ℝ) * (L : ℝ) ^ 2 := by
  let D : Set (Space (n + 1)) := {x | q x < c}
  have ho : IsOpen D := isOpen_lt hq.continuous continuous_const
  have hc : Convex ℝ D := by simpa only [D, mem_univ, true_and] using hqc.convex_lt c
  letI : CompactSpace (closure D) := isCompact_iff_compactSpace.mp hb.isCompact_closure
  letI : IsFiniteMeasure (volume.restrict D) := ⟨by simpa [D] using hb.measure_lt_top (μ := volume)⟩
  let T := continuousNeumannHeat W (by omega) ho hb hc hn hUL hUc hw
  change ∀ x, 0 ≤ T t (f ^ 2) x - (T t f x) ^ 2 ∧
    T t (f ^ 2) x - (T t f x) ^ 2 ≤ 2 * (t : ℝ) * (L : ℝ) ^ 2
  intro x
  refine ⟨continuousNeumannHeat_variance_nonneg W (by omega) ho hb hc hn hUL hUc hw t f x, ?_⟩
  rcases eq_or_lt_of_le (show (0 : ℝ≥0) ≤ t from bot_le) with ht | ht
  · subst t
    have hz : T 0 = ContinuousLinearMap.id ℝ _ :=
      continuousNeumannHeat_zero W (by omega) ho hb hc hn hUL hUc hw
    rw [hz]
    simp
  have hmono : ∀ y z, q y < c → q z < c →
      (0 : ℝ) * ‖y - z‖ ^ 2 ≤ inner ℝ (gradient U y - gradient U z) (y - z) := by
    intro y z hy hz
    have hyz := ConvexExhaustion.supporting_gradient hUcGlobal (hU.differentiable (by simp)) y z
    have hzy := ConvexExhaustion.supporting_gradient hUcGlobal (hU.differentiable (by simp)) z y
    rw [show z - y = -(y - z) by module, inner_neg_right] at hyz
    rw [zero_mul, inner_sub_left]
    linarith
  have hLip (s : ℝ≥0) : LipschitzWith L (T s f) := by
    have h := actual_neumann_twoPoint_contraction_global hq hqc hb hn hg hU W hw
      hUL hUc (le_refl (0 : ℝ)) hmono f hf s
    have hcoeff : (⟨decayingSlope 0 (L : ℝ) s, decayingSlope_nonneg L.coe_nonneg⟩ : ℝ≥0) = L := by
      ext
      simp [decayingSlope]
    rw [hcoeff] at h
    exact h
  obtain ⟨a, ha⟩ := show D.Nonempty from hn
  have hcl := ConvexExhaustion.sublevel_closure_of_point hq.continuous hqc ha
  have hfr := ConvexExhaustion.sublevel_frontier_of_point hq.continuous hqc ha
  have hcompact : IsCompact {y | q y ≤ c} := hcl ▸ hb.isCompact_closure
  obtain ⟨K, hK⟩ := compact_gradient_bound hcompact ⟨a, (show q a < c from ha).le⟩
    isOpen_univ hU.contDiffOn (subset_univ _)
  have hKg : ∀ y ∈ closure D, ‖gradient U y‖ ≤ K := by
    intro y hy
    apply hK y
    rwa [hcl] at hy
  have hgf : ∀ y ∈ frontier D, gradient q y ≠ 0 := by
    intro y hy
    apply hg y
    rwa [hfr] at hy
  have hrealF := actual_neumann_finite_realization hq hqc hb hn hg hU W hw (closureInput W ho hb f)
  have hrealG := actual_neumann_finite_realization hq hqc hb hn hg hU W hw (closureInput W ho hb (f ^ 2))
  have hzeroF : Tendsto (fun s : ℝ≥0 => T s f) (𝓝 0) (𝓝 f) :=
    continuousNeumannHeat_tendsto_zero W (by omega) ho hb hc hn hUL hUc hw f
  have hzeroG : Tendsto (fun s : ℝ≥0 => T s (f ^ 2)) (𝓝 0) (𝓝 (f ^ 2)) :=
    continuousNeumannHeat_tendsto_zero W (by omega) ho hb hc hn hUL hUc hw (f ^ 2)
  have herr : Tendsto (fun s : ℝ≥0 => ‖T s (f ^ 2) - (T s f) ^ 2‖) (𝓝 0) (𝓝 0) := by
    simpa only [sub_self, norm_zero] using (hzeroG.sub (hzeroF.pow 2)).norm
  have herrR : Tendsto (fun s : ℝ => ‖T (Real.toNNReal s) (f ^ 2) -
      (T (Real.toNNReal s) f) ^ 2‖) (𝓝[>] 0) (𝓝 0) := by
    have hm : Tendsto Real.toNNReal (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ≥0)) := by
      simpa only [Real.toNNReal_zero] using
        (continuous_real_toNNReal.continuousAt (x := (0 : ℝ))).tendsto.mono_left
          (show 𝓝[>] (0 : ℝ) ≤ 𝓝 (0 : ℝ) from nhdsWithin_le_nhds)
    exact herr.comp hm
  apply le_of_forall_pos_le_add
  intro ε hε
  have hev : ∀ᶠ s : ℝ in 𝓝[>] 0,
      0 < s ∧ s < (t : ℝ) ∧ ‖T (Real.toNNReal s) (f ^ 2) - (T (Real.toNNReal s) f) ^ 2‖ < ε := by
    filter_upwards [self_mem_nhdsWithin, (gt_mem_nhds (show (0 : ℝ) < t from ht)).filter_mono
      nhdsWithin_le_nhds, herrR.eventually (gt_mem_nhds hε)] with s hs hst he
    exact ⟨hs, hst, he⟩
  obtain ⟨s, hs, hst, herrs⟩ := hev.exists
  obtain ⟨JF, F, _hJF, _hJFpos, hIF, hF⟩ := hrealF s t hs hst
  obtain ⟨JG, G, _hJG, _hJGpos, hIG, hG⟩ := hrealG s t hs hst
  have hFval (τ : ℝ) (hτ : τ ∈ Icc s (t : ℝ)) (y : closure D) :
      F (τ, y.1) = T ⟨τ, hs.le.trans hτ.1⟩ f y :=
    hF.continuous_value hUL hUc hw hcl (t := ⟨τ, hs.le.trans hτ.1⟩) (hIF hτ) y
  have hGval (τ : ℝ) (hτ : τ ∈ Icc s (t : ℝ)) (y : closure D) :
      G (τ, y.1) = T ⟨τ, hs.le.trans hτ.1⟩ (f ^ 2) y :=
    hG.continuous_value hUL hUc hw hcl (t := ⟨τ, hs.le.trans hτ.1⟩) (hIG hτ) y
  have hregF (τ : ℝ) (hτ : τ ∈ Icc s (t : ℝ)) (y : Space (n + 1)) (hy : y ∈ closure D) :
      ContDiffAt ℝ 2 F (τ, y) :=
    (hF.regular τ (hIF hτ) y (by rwa [hcl] at hy)).of_le (by norm_num)
  have hregG (τ : ℝ) (hτ : τ ∈ Icc s (t : ℝ)) (y : Space (n + 1)) (hy : y ∈ closure D) :
      ContDiffAt ℝ 2 G (τ, y) :=
    (hG.regular τ (hIG hτ) y (by rwa [hcl] at hy)).of_le (by norm_num)
  have hbound := classical_heat_variance_comparison (s := s) (t := (t : ℝ)) (B := ε)
    hq hqc hb hn hgf (hU.differentiable (by simp)) hKg L.coe_nonneg hregF hregG
    (fun τ hτ y hy => hF.heat τ (hIF ⟨hτ.1.le, hτ.2⟩) y hy)
    (fun τ hτ y hy => hG.heat τ (hIG ⟨hτ.1.le, hτ.2⟩) y hy)
    (by
      intro τ hτ y hy
      let τn : ℝ≥0 := ⟨τ, hs.le.trans hτ.1.le⟩
      exact hF.gradient_le_of_lipschitz hUL hUc hw hcl
        (t := τn) (hIF ⟨hτ.1.le, hτ.2⟩) (hLip τn) hy)
    (by intro τ hτ y hy; exact hF.neumann τ (hIF hτ) y (by rwa [hfr] at hy))
    (by intro τ hτ y hy; exact hG.neumann τ (hIG hτ) y (by rwa [hfr] at hy))
    (by
      intro y hy
      have hsI : s ∈ Icc s (t : ℝ) := ⟨le_rfl, hst.le⟩
      rw [hFval s hsI ⟨y, hy⟩, hGval s hsI ⟨y, hy⟩]
      have hnrm := ContinuousMap.norm_coe_le_norm
        (T (Real.toNNReal s) (f ^ 2) - (T (Real.toNNReal s) f) ^ 2) ⟨y, hy⟩
      have htime : Real.toNNReal s = (⟨s, hs.le.trans hsI.1⟩ : ℝ≥0) := by
        ext; exact Real.coe_toNNReal _ hs.le
      rw [htime] at hnrm herrs
      simp only [ContinuousMap.sub_apply, ContinuousMap.pow_apply, Real.norm_eq_abs] at hnrm
      have he := (le_abs_self _).trans (hnrm.trans herrs.le)
      nlinarith [sq_nonneg (L : ℝ)])
  have hh := hbound t ⟨hst.le, le_rfl⟩ x.1 x.2
  rw [hFval t ⟨hst.le, le_rfl⟩ x, hGval t ⟨hst.le, le_rfl⟩ x] at hh
  change T t (f ^ 2) x - (T t f x) ^ 2 - 2 * (L : ℝ) ^ 2 * (t : ℝ) ≤ ε at hh
  nlinarith

end HotSpots.WeightedSobolev
