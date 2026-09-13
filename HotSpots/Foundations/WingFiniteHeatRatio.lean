import HotSpots.Foundations.WingFiniteHeatBounds
import HotSpots.Foundations.HeatRatioBounds
import HotSpots.Foundations.PolynomialBarrelHeatPullback

/-! Pointwise finite-wing heat estimates give the exact compact space-time ratio. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
open MeasureTheory Set Filter Metric
open scoped NNReal Topology
namespace HotSpots.Wing
open WeightedSobolev
local instance ratioWingCompact (n : ℕ) (m : ℝ) : CompactSpace (closure (domain n m)) :=
  wingHeatCompact n m
variable {n : ℕ} {m : ℝ} (hn : 0 < n) (hm : 0 < m)
  (B : Barrel.PolynomialBase (domain n m))

theorem heatProfile_eq_rescaled (lam : ℝ) (f : C(closure (domain n m), ℝ))
    (t : ℝ≥0) (x : closure (domain n m)) :
    B.heatProfile lam f ((t : ℝ), x.val) = rescaledHeat hn hm lam f t x := by
  rw [Barrel.PolynomialBase.heatProfile, closureExtend_apply _ x.property, Real.toNNReal_coe]
  rfl

theorem finite_heat_ratio_lower {δ T : ℝ≥0} {lam r : ℝ} (hlam : 0 ≤ lam) (hr : 0 ≤ r)
    (f : C(closure (domain n m), ℝ))
    (hbound : ∀ t ∈ Icc 0 T, ∀ x : closure (domain n m),
      x.val ∈ frontier (domain n m) → rescaledHeat hn hm lam f t x ≤ Real.exp (lam * (δ : ℝ)))
    (a : closure (domain n m))
    (hhot : r < rescaledHeat hn hm lam f T a / Real.exp (lam * (δ : ℝ))) :
    r < compactHeatRatio (Icc (0 : ℝ) T ×ˢ closure (domain n m))
      (Icc (0 : ℝ) T ×ˢ frontier (domain n m)) (B.heatProfile lam f) := by
  have hF := B.heatProfile_continuousOn T.coe_nonneg lam f
  have hsubset : Icc (0 : ℝ) T ×ˢ frontier (domain n m) ⊆
      Icc (0 : ℝ) T ×ˢ closure (domain n m) := fun x hx => ⟨hx.1, frontier_subset_closure hx.2⟩
  have hFB := hF.mono hsubset
  have hcompact := (isCompact_Icc (a := (0 : ℝ)) (b := (T : ℝ))).prod (domain_bounded n m).isCompact_closure
  have hbcompact := (isCompact_Icc (a := (0 : ℝ)) (b := (T : ℝ))).prod
    ((domain_bounded n m).isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure)
  have hnB : (Icc (0 : ℝ) T ×ˢ frontier (domain n m)).Nonempty :=
    (nonempty_Icc.mpr T.coe_nonneg).prod (StatementAudit.frontier_nonempty (domain_isBoundedConvex hn hm))
  apply compactHeatRatio_strict_lower (x := ((T : ℝ), a.val)) hcompact hbcompact hnB hF hFB
    (Real.one_le_exp_iff.mpr (mul_nonneg hlam δ.coe_nonneg))
  · rintro ⟨t, x⟩ ⟨ht, hx⟩
    have hh := hbound ⟨t, ht.1⟩ ⟨zero_le, by exact_mod_cast ht.2⟩
      ⟨x, frontier_subset_closure hx⟩ hx
    rwa [← heatProfile_eq_rescaled hn hm B] at hh
  · exact ⟨⟨T.coe_nonneg, le_rfl⟩, a.property⟩
  · rw [heatProfile_eq_rescaled hn hm B]
    exact (mul_nonneg hr (Real.exp_pos _).le).trans
      ((lt_div_iff₀ (Real.exp_pos _)).mp hhot).le
  · rwa [heatProfile_eq_rescaled hn hm B]

end HotSpots.Wing
