import HotSpots.Heat.Comparison.LevelHeatComparison
import HotSpots.Heat.Comparison.ActualHeatVariance

/-! Pass ordered-level comparison from positive-strip classical realizations
to the actual continuous Neumann heat, using uniform continuity at time zero. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
open MeasureTheory Set Filter Laplacian
open scoped Topology ContDiff NNReal

namespace HotSpots.WeightedSobolev
open ClassicalPDE
variable {n : ℕ} {q : Space (n + 1) → ℝ} {c r : ℝ} {a : Space (n + 1)}

theorem actual_neumann_level_monotone
    (hq : ContDiff ℝ ∞ q) (hqc : ConvexOn ℝ univ q)
    (hb : Bornology.IsBounded {x | q x < c})
    (hn : ({x | q x < c} : Set (Space (n + 1))).Nonempty)
    (hg : ∀ x, q x = c → gradient q x ≠ 0)
    (hr : 0 < r) (hinner : Metric.ball a r ⊆ {x | q x < c})
    (W : Weight {x | q x < c})
    (hw : ∀ᵐ x ∂volume.restrict {x | q x < c}, (W.density x : ℝ) = Real.exp (-(0 : ℝ)))
    {LU : ℝ≥0} (hUL : LipschitzOnWith LU (fun _ : Space (n + 1) => (0 : ℝ)) {x | q x < c})
    (hUc : ConvexOn ℝ {x | q x < c} (fun _ : Space (n + 1) => (0 : ℝ)))
    [CompactSpace (closure {x | q x < c})]
    [IsFiniteMeasure (volume.restrict {x | q x < c})]
    (f : C(closure {x | q x < c}, ℝ))
    (hf : ∀ x y : closure {x | q x < c}, q x ≤ q y → f x ≤ f y)
    (hlevel : ∀ t : ℝ≥0, ∀ x y : closure {x | q x < c}, q x = q y →
      continuousNeumannHeat W (Nat.succ_pos n) (isOpen_lt hq.continuous continuous_const) hb
        (by simpa only [mem_univ, true_and] using hqc.convex_lt c) hn hUL hUc hw t f x =
      continuousNeumannHeat W (Nat.succ_pos n) (isOpen_lt hq.continuous continuous_const) hb
        (by simpa only [mem_univ, true_and] using hqc.convex_lt c) hn hUL hUc hw t f y)
    (t : ℝ≥0) :
    ∀ x y : closure {x | q x < c}, q x ≤ q y →
      continuousNeumannHeat W (Nat.succ_pos n) (isOpen_lt hq.continuous continuous_const) hb
        (by simpa only [mem_univ, true_and] using hqc.convex_lt c) hn hUL hUc hw t f x ≤
      continuousNeumannHeat W (Nat.succ_pos n) (isOpen_lt hq.continuous continuous_const) hb
        (by simpa only [mem_univ, true_and] using hqc.convex_lt c) hn hUL hUc hw t f y := by
  let D : Set (Space (n + 1)) := {x | q x < c}
  have ho : IsOpen D := isOpen_lt hq.continuous continuous_const
  have hc : Convex ℝ D := by simpa only [D, mem_univ, true_and] using hqc.convex_lt c
  let T := continuousNeumannHeat W (Nat.succ_pos n) ho hb hc hn hUL hUc hw
  change ∀ x y : closure D, q x ≤ q y → T t f x ≤ T t f y
  intro x y hxy
  rcases eq_or_lt_of_le (show (0 : ℝ≥0) ≤ t from bot_le) with ht | ht
  · subst t
    have hz : T 0 = ContinuousLinearMap.id ℝ _ :=
      continuousNeumannHeat_zero W (Nat.succ_pos n) ho hb hc hn hUL hUc hw
    rw [hz]
    exact hf x y hxy
  obtain ⟨b, hbD⟩ := show D.Nonempty from hn
  have hcl := ConvexExhaustion.sublevel_closure_of_point hq.continuous hqc hbD
  have hcompact : IsCompact {z | q z ≤ c} := hcl ▸ hb.isCompact_closure
  have hreal := actual_neumann_finite_realization hq hqc hb hn hg contDiff_const W hw
    (closureInput W ho hb f)
  have hzero : Tendsto (fun s : ℝ≥0 => T s f) (𝓝 0) (𝓝 f) :=
    continuousNeumannHeat_tendsto_zero W (Nat.succ_pos n) ho hb hc hn hUL hUc hw f
  have herr : Tendsto (fun s : ℝ≥0 => ‖T s f - f‖) (𝓝 0) (𝓝 0) := by
    simpa only [sub_self, norm_zero] using (hzero.sub_const f).norm
  have herrR : Tendsto (fun s : ℝ => ‖T (Real.toNNReal s) f - f‖) (𝓝[>] 0) (𝓝 0) := by
    have hm : Tendsto Real.toNNReal (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ≥0)) := by
      simpa only [Real.toNNReal_zero] using
        (continuous_real_toNNReal.continuousAt (x := (0 : ℝ))).tendsto.mono_left
          (show 𝓝[>] (0 : ℝ) ≤ 𝓝 (0 : ℝ) from nhdsWithin_le_nhds)
    exact herr.comp hm
  apply le_of_forall_pos_le_add
  intro ε hε
  have hev : ∀ᶠ s : ℝ in 𝓝[>] 0,
      0 < s ∧ s < (t : ℝ) ∧ ‖T (Real.toNNReal s) f - f‖ < ε / 2 := by
    filter_upwards [self_mem_nhdsWithin, (gt_mem_nhds (show (0 : ℝ) < t from ht)).filter_mono
      nhdsWithin_le_nhds, herrR.eventually (gt_mem_nhds (half_pos hε))] with s hs hst he
    exact ⟨hs, hst, he⟩
  obtain ⟨s, hs, hst, herrs⟩ := hev.exists
  obtain ⟨J, F, _hJ, _hJpos, hIF, hF⟩ := hreal s t hs hst
  have hFval (τ : ℝ) (hτ : τ ∈ Icc s (t : ℝ)) (z : closure D) :
      F (τ, z.1) = T ⟨τ, hs.le.trans hτ.1⟩ f z :=
    hF.continuous_value hUL hUc hw hcl (t := ⟨τ, hs.le.trans hτ.1⟩) (hIF hτ) z
  have hreg : CylinderRegularity (fun τ z => F (τ, z))
      (fun τ z => directional timeDirection F (τ, z)) s t {z | q z ≤ c} :=
    cylinderRegularity_of_contDiffAt (fun τ hτ z hz =>
      (hF.regular τ (hIF hτ) z hz).of_le (by norm_num))
  have hbound := level_heat_comparison (B := 2 * ‖T (Real.toNNReal s) f - f‖)
    hq hqc hcompact hg hr hinner hreg
    (by
      intro τ hτ z hz
      have hh := hF.heat τ (hIF ⟨hτ.1.le, hτ.2⟩) z hz
      have hzeroGrad : gradient (fun _ : Space (n + 1) => (0 : ℝ)) z = 0 := by
        simp only [gradient, fderiv_const_apply, map_zero]
      rw [hzeroGrad, inner_zero_left, sub_zero,
        show spatialSlice F τ = (fun z => F (τ, z)) from rfl] at hh
      exact hh)
    (fun τ hτ z hz => hF.neumann τ (hIF ⟨hτ.1.le, hτ.2⟩) z hz)
    (by
      intro τ hτ u hu v hv huv
      have hucl : u ∈ closure D := by rwa [hcl]
      have hvcl : v ∈ closure D := by rwa [hcl]
      rw [hFval τ hτ ⟨u, hucl⟩, hFval τ hτ ⟨v, hvcl⟩]
      exact hlevel _ ⟨u, hucl⟩ ⟨v, hvcl⟩ huv)
    (by positivity)
    (by
      intro u hu v hv huv
      have hucl : u ∈ closure D := by rwa [hcl]
      have hvcl : v ∈ closure D := by rwa [hcl]
      have hsI : s ∈ Icc s (t : ℝ) := ⟨le_rfl, hst.le⟩
      rw [hFval s hsI ⟨u, hucl⟩, hFval s hsI ⟨v, hvcl⟩]
      have hsu : Real.toNNReal s = (⟨s, hs.le.trans hsI.1⟩ : ℝ≥0) := by
        ext; exact Real.coe_toNNReal _ hs.le
      rw [← hsu]
      have hnu := ContinuousMap.norm_coe_le_norm (T (Real.toNNReal s) f - f) ⟨u, hucl⟩
      have hnv := ContinuousMap.norm_coe_le_norm (T (Real.toNNReal s) f - f) ⟨v, hvcl⟩
      simp only [ContinuousMap.sub_apply, Real.norm_eq_abs] at hnu hnv
      have huf := hf ⟨u, hucl⟩ ⟨v, hvcl⟩ huv
      have ha := (abs_le.mp hnu).2
      have hb' := (abs_le.mp hnv).1
      linarith)
  have hxq : q x ≤ c := (show closure D ⊆ {z | q z ≤ c} from hcl.subset) x.2
  have hyq : q y ≤ c := (show closure D ⊆ {z | q z ≤ c} from hcl.subset) y.2
  have hh := hbound t ⟨hst.le, le_rfl⟩ x.1 hxq y.1 hyq hxy
  rw [hFval t ⟨hst.le, le_rfl⟩ x, hFval t ⟨hst.le, le_rfl⟩ y] at hh
  change T t f x - T t f y ≤ 2 * ‖T (Real.toNNReal s) f - f‖ at hh
  linarith

end HotSpots.WeightedSobolev
