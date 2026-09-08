import HotSpots.Definitions

/-! A smooth compact zero-integral test on an interval has a smooth
primitive whose entire closed support stays inside that interval. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Function
open scoped Topology ContDiff

namespace HotSpots.RealLine

theorem compact_zero_test_primitive {I : Set ℝ} (hI : Convex ℝ I) {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (hs : tsupport f ⊆ I)
    (hz : ∫ x, f x = 0) :
    ∃ P : ℝ → ℝ, ContDiff ℝ ∞ P ∧ HasCompactSupport P ∧ tsupport P ⊆ I ∧ deriv P = f := by
  by_cases hn : (tsupport f).Nonempty
  · let l := sInf (tsupport f)
    let r := sSup (tsupport f)
    have hl : l ∈ tsupport f := hc.sInf_mem hn
    have hr : r ∈ tsupport f := hc.sSup_mem hn
    have hsub : tsupport f ⊆ Icc l r := hc.isBounded.subset_Icc_sInf_sSup
    have hhull : Icc l r ⊆ I := hI.ordConnected.out (hs hl) (hs hr)
    let a := l - 1
    let P := fun x : ℝ => ∫ t in a..x, f t
    have hd (x : ℝ) : HasDerivAt P (f x) x :=
      intervalIntegral.integral_hasDerivAt_right (hf.continuous.intervalIntegrable _ _)
        hf.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuous.continuousAt
    have hderiv : deriv P = f := funext fun x => (hd x).deriv
    have hsm : ContDiff ℝ ∞ P := contDiff_infty_iff_deriv.mpr
      ⟨fun x => (hd x).differentiableAt, hderiv ▸ hf⟩
    have hleft {x : ℝ} (hx : x < l) : P x = 0 := by
      have he : EqOn f (fun _ => 0) (uIcc a x) := by
        intro t ht
        have ht' : t ≤ max a x := ht.2
        have ham : max a x < l := max_lt (by dsimp only [a]; linarith) hx
        exact image_eq_zero_of_notMem_tsupport (fun h => (not_le.mpr (ht'.trans_lt ham)) (hsub h).1)
      exact (intervalIntegral.integral_congr he).trans (by simp)
    have hright {x : ℝ} (hx : r < x) : P x = 0 := by
      have hs' : support f ⊆ Ioc a x := by
        intro t ht
        have hb := hsub (subset_tsupport f ht)
        exact ⟨by dsimp only [a]; linarith [hb.1], hb.2.trans hx.le⟩
      exact (intervalIntegral.integral_eq_integral_of_support_subset hs').trans hz
    have hsupport : support P ⊆ Icc l r := by
      intro x hx
      constructor
      · by_contra h
        exact hx (hleft (lt_of_not_ge h))
      · by_contra h
        exact hx (hright (lt_of_not_ge h))
    have hclosed : tsupport P ⊆ Icc l r := closure_minimal hsupport isClosed_Icc
    exact ⟨P, hsm, isCompact_Icc.of_isClosed_subset (isClosed_tsupport P) hclosed,
      hclosed.trans hhull, hderiv⟩
  · have he : f = 0 := by
      funext x
      exact image_eq_zero_of_notMem_tsupport (fun hx => hn ⟨x, hx⟩)
    subst f
    exact ⟨0, contDiff_const, HasCompactSupport.zero, by simp, by ext x; simp⟩

end HotSpots.RealLine
