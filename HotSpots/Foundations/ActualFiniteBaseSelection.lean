import HotSpots.Foundations.ActualFiniteWingFamily
import HotSpots.Foundations.WingBarrelEigen
import HotSpots.Foundations.WingFiniteHeatRatio
import HotSpots.Foundations.FiniteWeightedBase

/-! Select one finite stiffness from the actual eigenfunction family and strict heat bounds. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
open MeasureTheory Set Filter Metric
open scoped NNReal Topology
namespace HotSpots.Wing
open WeightedSobolev
local instance selectedBaseCompact (n : ℕ) (m : ℝ) : CompactSpace (closure (domain n m)) :=
  wingHeatCompact n m

variable {n : ℕ} {c m : ℝ≥0} {hn : 0 < n} {hm : 0 < (m : ℝ)}
  {hM : ∀ y : Space n, ‖y‖ ≤ 3 * Real.sqrt n → 4 * excessSum (c : ℝ) y ≤ (m : ℝ) ^ 2}
  {lam0 : ℝ} {Q : ℝ≥0} {core : Space (n + 1) → ℝ}

theorem ActualFiniteWingFamily.select_base (A : ActualFiniteWingFamily hn hm hM lam0 Q core)
    {δ T : ℝ≥0} (hδT : δ ≤ T) (hlam0 : 0 ≤ lam0) (hsep : 2 * lam0 * (T : ℝ) < 1)
    {b : ℝ} (hb : 0 ≤ b) (hsmall : Real.exp (lam0 * (T : ℝ)) * b < 1)
    (hcold : ∀ t ∈ Icc δ T, ∀ x : closure (domain n m),
      x.val ∈ frontier (domain n m) →
        |heat hn hm t (continuousRestriction (closure (domain n m)) A.phi) x| ≤ b)
    (a : closure (domain n m)) {r : ℝ} (hr : 0 ≤ r)
    (hhot : r < Real.exp (lam0 * ((T : ℝ) - δ)) *
      heat hn hm T (continuousRestriction (closure (domain n m)) A.phi) a)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ W : FiniteWeightedBase T r, |W.base.value - lam0| < ε := by
  let lambda := firstValue c.coe_nonneg hm hM hn A.extension_lipschitz
  let f := fun ell x => A.f ell x / maxOn (closure (domain n m)) (fun x => |A.f ell x|)
  let fC := fun ell => continuousRestriction (closure (domain n m)) (f ell)
  have hinit : ∀ᶠ ell : ℝ in atTop, ∀ x, fC ell x ≤ 1 := by
    filter_upwards [A.eventual] with ell he x
    rw [continuousRestriction_apply (he.2.2.1.div_const _)]
    apply (div_le_one he.2.1).mpr
    exact (le_abs_self _).trans ((StatementAudit.maxOn_isLUB
      (domain_bounded n m).isCompact_closure ((domain_nonempty hn hm).mono subset_closure)
      he.2.2.1.abs).1 ⟨x.val, x.property, rfl⟩)
  have hheat := finite_heat_bounds hn hm hδT hlam0 A.value_tendsto
    (Eventually.of_forall fun ell => (firstValue_pos c.coe_nonneg hm hM hn A.extension_lipschitz ell).le)
    hinit (A.heat_tendsto T) hb hsmall hcold a hhot
  have hs := (A.value_tendsto.const_mul 2).mul_const (T : ℝ)
  have hd : Tendsto (fun ell => |lambda ell - lam0|) atTop (𝓝 0) := by
    simpa only [sub_self, abs_zero] using (A.value_tendsto.sub_const lam0).abs
  obtain ⟨ell, hell, hdata, hbound, hspec, hdist⟩ := (show ∀ᶠ ell : ℝ in atTop,
      0 ≤ ell ∧ _ ∧ _ ∧ 2 * lambda ell * (T : ℝ) < 1 ∧ |lambda ell - lam0| < ε from by
    filter_upwards [eventually_ge_atTop (0 : ℝ), A.eventual, hheat,
      hs.eventually (gt_mem_nhds hsep), hd.eventually (gt_mem_nhds hε)] with ell h0 h1 h2 h3 h4
    exact ⟨h0, h1, h2, h3, h4⟩).exists
  obtain ⟨B, hV, hw, hv⟩ := exists_barrel_base c.coe_nonneg hm hM hn A.extension_lipschitz
    A.extension_convex (fun z hz => (by norm_num : (0 : ℝ) ≤ 1).trans (A.extension_positive z hz)) hell
  obtain ⟨u, hu, hunit, hsimple, hrep⟩ := barrel_eigen_transport c.coe_nonneg hm hM hn
    A.extension_lipschitz B hw hv (A.u ell) (A.eigen ell) (A.unit ell) hdata.1 hdata.2.2.2.1
  have hratio : r < B.heatRatio T (f ell) := by
    unfold Barrel.PolynomialBase.heatRatio
    rw [hv]
    exact finite_heat_ratio_lower hn hm B
      (firstValue_pos c.coe_nonneg hm hM hn A.extension_lipschitz ell).le hr (fC ell)
      hbound.1 a hbound.2
  refine ⟨{ dimension := n + 1
            domain := domain n m
            base := B
            potential_neighborhood := ?_
            u := u
            eigen := hu
            unit := hunit
            simple := hsimple
            phi := A.f ell
            continuous := hdata.2.2.1
            represents := hrep
            maximum_pos := hdata.2.1
            signed_maximum := hdata.2.2.2.2
            separation := ?_
            heat_ratio := hratio }, ?_⟩
  · refine ⟨neighborhood n m, neighborhood_open n m, closure_domain_subset_neighborhood hn m, ?_, ?_⟩
    · rw [hV]
      exact potential_convex c.coe_nonneg hm hM A.extension_convex hell
    · rw [hV]
      exact potential_lipschitzOn c.coe_nonneg hm hM A.extension_lipschitz ell
  · simpa only [hv] using hspec
  · change |B.value - lam0| < ε
    simpa only [hv] using hdist

end HotSpots.Wing
