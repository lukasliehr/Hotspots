import HotSpots.Core.Interval.IntervalODEUniqueness

/-! Compact-interval linear uniqueness from an arbitrary initial point,
including the right endpoint, by reversing time and restricting intervals. -/

noncomputable section
set_option autoImplicit false
open Set Filter
open scoped Topology

namespace HotSpots.IntervalODE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem zero_of_zero_final {a b : ℝ} {B : ℝ → E →L[ℝ] E} {f : ℝ → E}
    (hB : ContinuousOn B (Icc a b)) (hf : ContinuousOn f (Icc a b))
    (hd : ∀ t ∈ Icc a b, HasDerivWithinAt f (B t (f t)) (Icc a b) t) (h0 : f b = 0) :
    ∀ t ∈ Icc a b, f t = 0 := by
  have hmap : MapsTo (fun t : ℝ => -t) (Icc (-b) (-a)) (Icc a b) := by
    intro t ht
    constructor <;> linarith [ht.1, ht.2]
  have hBR : ContinuousOn (fun t => -(B (-t))) (Icc (-b) (-a)) :=
    (hB.comp continuousOn_id.neg hmap).neg
  have hFR : ContinuousOn (fun t => f (-t)) (Icc (-b) (-a)) :=
    hf.comp continuousOn_id.neg hmap
  have hDR : ∀ t ∈ Icc (-b) (-a), HasDerivWithinAt (fun s => f (-s))
      ((-(B (-t))) (f (-t))) (Icc (-b) (-a)) t := by
    intro t ht
    simpa only [Function.comp_def, neg_smul, one_smul, neg_apply] using
      (hd (-t) (hmap ht)).scomp t (hasDerivAt_id t).neg.hasDerivWithinAt hmap
  have hz := zero_of_zero_initial hBR hFR hDR (by simpa only [neg_neg] using h0)
  intro t ht
  have htR : -t ∈ Icc (-b) (-a) := by constructor <;> linarith [ht.1, ht.2]
  simpa only [neg_neg] using hz (-t) htR

theorem zero_of_zero_at {a b c : ℝ} {B : ℝ → E →L[ℝ] E} {f : ℝ → E}
    (hB : ContinuousOn B (Icc a b)) (hf : ContinuousOn f (Icc a b))
    (hd : ∀ t ∈ Icc a b, HasDerivWithinAt f (B t (f t)) (Icc a b) t)
    (hc : c ∈ Icc a b) (h0 : f c = 0) : ∀ t ∈ Icc a b, f t = 0 := by
  have hleft : Icc a c ⊆ Icc a b := Icc_subset_Icc le_rfl hc.2
  have hright : Icc c b ⊆ Icc a b := Icc_subset_Icc hc.1 le_rfl
  have hL := zero_of_zero_final (hB.mono hleft) (hf.mono hleft)
    (fun t ht => (hd t (hleft ht)).mono hleft) h0
  have hR := zero_of_zero_initial (hB.mono hright) (hf.mono hright)
    (fun t ht => (hd t (hright ht)).mono hright) h0
  intro t ht
  by_cases htc : t ≤ c
  · exact hL t ⟨ht.1, htc⟩
  · exact hR t ⟨(le_of_not_ge htc), ht.2⟩

end HotSpots.IntervalODE
