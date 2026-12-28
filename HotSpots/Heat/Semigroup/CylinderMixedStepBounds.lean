import HotSpots.Heat.Semigroup.CylinderMixedStep

/-! Interval and essential-supremum bounds for the actual mixed resolvents. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.Cylinder

open WeightedSobolev

variable {n : ℕ} {A : ℝ} {B : Set (Space n)} (hA : 0 < A) (ho : IsOpen B)
  (hb : Bornology.IsBounded B) (hc : Convex ℝ B) (hn : B.Nonempty)
  (W : Weight (domain A B))

theorem mixedStep_lower_bound (s : ℝ) (hs : 0 < s) (f : ScalarL2 W) (c : ℝ) (hc0 : c ≤ 0)
    (hf : ∀ᵐ x ∂W.measure, c ≤ f x) : ∀ᵐ x ∂W.measure, c ≤ mixedStep hA ho hb hc hn W s hs f x := by
  have hneg : ∀ᵐ x ∂W.measure, (-f) x ≤ -c := by
    filter_upwards [hf, Lp.coeFn_neg f] with x hx hfx
    rw [hfx, Pi.neg_apply]
    exact neg_le_neg hx
  have hout := mixedStep_upper_bound hA ho hb hc hn W s hs (-f) (-c) (neg_nonneg.mpr hc0) hneg
  rw [map_neg] at hout
  filter_upwards [hout, Lp.coeFn_neg (mixedStep hA ho hb hc hn W s hs f)] with x hx hnegx
  rw [hnegx, Pi.neg_apply] at hx
  exact neg_le_neg_iff.mp hx

theorem mixedStep_unit_interval (s : ℝ) (hs : 0 < s) (f : ScalarL2 W)
    (hf : ∀ᵐ x ∂W.measure, f x ∈ Icc 0 1) :
    ∀ᵐ x ∂W.measure, mixedStep hA ho hb hc hn W s hs f x ∈ Icc 0 1 := by
  filter_upwards [mixedStep_nonnegative hA ho hb hc hn W s hs f (hf.mono fun _ hx => hx.1),
    mixedStep_upper_bound hA ho hb hc hn W s hs f 1 zero_le_one (hf.mono fun _ hx => hx.2)] with x hx hy
  exact ⟨hx, hy⟩

theorem mixedStep_ae_norm_le (s : ℝ) (hs : 0 < s) (f : ScalarL2 W) (c : ℝ) (hc0 : 0 ≤ c)
    (hf : ∀ᵐ x ∂W.measure, ‖f x‖ ≤ c) :
    ∀ᵐ x ∂W.measure, ‖mixedStep hA ho hb hc hn W s hs f x‖ ≤ c := by
  have hlo : ∀ᵐ x ∂W.measure, -c ≤ f x := by
    filter_upwards [hf] with x hx
    exact (abs_le.mp (by simpa only [Real.norm_eq_abs] using hx)).1
  have hhi : ∀ᵐ x ∂W.measure, f x ≤ c := by
    filter_upwards [hf] with x hx
    exact (abs_le.mp (by simpa only [Real.norm_eq_abs] using hx)).2
  filter_upwards [mixedStep_lower_bound hA ho hb hc hn W s hs f (-c) (neg_nonpos.mpr hc0) hlo,
    mixedStep_upper_bound hA ho hb hc hn W s hs f c hc0 hhi] with x hx hy
  rw [Real.norm_eq_abs]
  exact abs_le.mpr ⟨hx, hy⟩

theorem mixedStep_eLpNorm_top_le (s : ℝ) (hs : 0 < s) (f : ScalarL2 W)
    (hf : MemLp f (⊤ : ENNReal) W.measure) :
    eLpNorm (mixedStep hA ho hb hc hn W s hs f) (⊤ : ENNReal) W.measure ≤ eLpNorm f (⊤ : ENNReal) W.measure := by
  have hfin : eLpNormEssSup f W.measure ≠ ⊤ := by
    simpa only [eLpNorm_exponent_top] using hf.2.ne
  have hbound : ∀ᵐ x ∂W.measure, ‖f x‖ ≤ (eLpNormEssSup f W.measure).toReal := by
    filter_upwards [ae_le_eLpNormEssSup (f := ⇑f)] with x hx
    simpa using ENNReal.toReal_mono hfin hx
  have hout := mixedStep_ae_norm_le hA ho hb hc hn W s hs f _ ENNReal.toReal_nonneg hbound
  simpa only [eLpNorm_exponent_top, ENNReal.ofReal_toReal hfin] using eLpNormEssSup_le_of_ae_bound hout

theorem mixedStep_memLp_top (s : ℝ) (hs : 0 < s) (f : ScalarL2 W)
    (hf : MemLp f (⊤ : ENNReal) W.measure) : MemLp (mixedStep hA ho hb hc hn W s hs f) (⊤ : ENNReal) W.measure :=
  ⟨Lp.aestronglyMeasurable _, (mixedStep_eLpNorm_top_le hA ho hb hc hn W s hs f hf).trans_lt hf.2⟩

end HotSpots.Cylinder
