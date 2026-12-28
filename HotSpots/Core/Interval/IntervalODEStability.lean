import HotSpots.Core.Interval.IntervalODETwoSided

/-! Quantitative stability of compact-interval linear systems with identical
right-end Cauchy data, obtained by time reversal and Gronwall's inequality. -/

noncomputable section
set_option autoImplicit false
open Set Filter
open scoped Topology

namespace HotSpots.IntervalODE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem norm_le_gronwall_of_zero_initial {a b K ε : ℝ} {f f' : ℝ → E}
    (hf : ContinuousOn f (Icc a b))
    (hd : ∀ t ∈ Icc a b, HasDerivWithinAt f (f' t) (Icc a b) t)
    (h0 : f a = 0) (hb : ∀ t ∈ Icc a b, ‖f' t‖ ≤ K * ‖f t‖ + ε) :
    ∀ t ∈ Icc a b, ‖f t‖ ≤ gronwallBound 0 K ε (t - a) := by
  apply norm_le_gronwallBound_of_norm_deriv_right_le hf
  · intro t ht
    exact (hd t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (Filter.mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc ht.1 le_rfl))
  · simp only [h0, norm_zero, le_refl]
  · intro t ht
    exact hb t (Ico_subset_Icc_self ht)

theorem norm_le_gronwall_of_zero_final {a b K ε : ℝ} {f f' : ℝ → E}
    (hf : ContinuousOn f (Icc a b))
    (hd : ∀ t ∈ Icc a b, HasDerivWithinAt f (f' t) (Icc a b) t)
    (h0 : f b = 0) (hb : ∀ t ∈ Icc a b, ‖f' t‖ ≤ K * ‖f t‖ + ε) :
    ∀ t ∈ Icc a b, ‖f t‖ ≤ gronwallBound 0 K ε (b - t) := by
  have hmap : MapsTo (fun t : ℝ => -t) (Icc (-b) (-a)) (Icc a b) := by
    intro t ht
    constructor <;> linarith [ht.1, ht.2]
  have hR := norm_le_gronwall_of_zero_initial (f := fun t => f (-t)) (f' := fun t => -f' (-t))
    (hf.comp continuousOn_id.neg hmap) (fun t ht => ?_) (by simpa only [neg_neg] using h0)
    (fun t ht => by simpa only [norm_neg] using hb (-t) (hmap ht))
  · intro t ht
    have htR : -t ∈ Icc (-b) (-a) := by constructor <;> linarith [ht.1, ht.2]
    have h := hR (-t) htR
    simpa only [neg_neg, neg_sub_neg] using h
  · simpa only [Function.comp_def, neg_smul, one_smul] using
      (hd (-t) (hmap ht)).scomp t (hasDerivAt_id t).neg.hasDerivWithinAt hmap

theorem linear_system_difference_bound {a b K δ M : ℝ}
    {B C : ℝ → E →L[ℝ] E} {f g : ℝ → E}
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hdf : ∀ t ∈ Icc a b, HasDerivWithinAt f (B t (f t)) (Icc a b) t)
    (hdg : ∀ t ∈ Icc a b, HasDerivWithinAt g (C t (g t)) (Icc a b) t)
    (hEnd : f b = g b) (hK : 0 ≤ K) (hδ : 0 ≤ δ) (hM : 0 ≤ M)
    (hB : ∀ t ∈ Icc a b, ‖B t‖ ≤ K)
    (hBC : ∀ t ∈ Icc a b, ‖B t - C t‖ ≤ δ)
    (hG : ∀ t ∈ Icc a b, ‖g t‖ ≤ M) :
    ∀ t ∈ Icc a b, ‖f t - g t‖ ≤ gronwallBound 0 K (δ * M) (b - a) := by
  have hbound : ∀ t ∈ Icc a b,
      ‖B t (f t) - C t (g t)‖ ≤ K * ‖f t - g t‖ + δ * M := by
    intro t ht
    have he : B t (f t) - C t (g t) = B t (f t - g t) + (B t - C t) (g t) := by
      simp only [map_sub, sub_apply]
      abel
    rw [he]
    apply (norm_add_le _ _).trans
    apply add_le_add
    · exact ((B t).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (hB t ht) (norm_nonneg _))
    · exact ((B t - C t).le_opNorm _).trans
        (mul_le_mul (hBC t ht) (hG t ht) (norm_nonneg _) hδ)
  have h := norm_le_gronwall_of_zero_final (hf.sub hg)
    (fun t ht => (hdf t ht).sub (hdg t ht)) (by simp only [Pi.sub_apply, hEnd, sub_self]) hbound
  intro t ht
  exact (h t ht).trans ((gronwallBound_mono (by norm_num) (mul_nonneg hδ hM) hK)
    (sub_le_sub_left ht.1 b))

end HotSpots.IntervalODE
