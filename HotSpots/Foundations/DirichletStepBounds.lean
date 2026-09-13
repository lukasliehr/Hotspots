import HotSpots.Foundations.DirichletStep

/-! Interval and essential-supremum bounds for the actual Dirichlet resolvents. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.Dirichlet

open WeightedSobolev

variable {d : ℕ} {D : Set (Space d)} (W : Weight D)
  (ho : IsOpen D) (hb : Bornology.IsBounded D) (hc : Convex ℝ D) (hn : D.Nonempty)
include ho hb hc hn

theorem step_lower_bound (s : ℝ) (hs : 0 < s) (f : ScalarL2 W) (c : ℝ) (hc0 : c ≤ 0)
    (hf : ∀ᵐ x ∂W.measure, c ≤ f x) : ∀ᵐ x ∂W.measure, c ≤ step W s hs f x := by
  have hneg : ∀ᵐ x ∂W.measure, (-f) x ≤ -c := by
    filter_upwards [hf, Lp.coeFn_neg f] with x hx hfx
    rw [hfx, Pi.neg_apply]
    exact neg_le_neg hx
  have hout := step_upper_bound W ho hb hc hn s hs (-f) (-c) (neg_nonneg.mpr hc0) hneg
  rw [map_neg] at hout
  filter_upwards [hout, Lp.coeFn_neg (step W s hs f)] with x hx hnegx
  rw [hnegx, Pi.neg_apply] at hx
  exact neg_le_neg_iff.mp hx

theorem step_unit_interval (s : ℝ) (hs : 0 < s) (f : ScalarL2 W)
    (hf : ∀ᵐ x ∂W.measure, f x ∈ Icc 0 1) :
    ∀ᵐ x ∂W.measure, step W s hs f x ∈ Icc 0 1 := by
  filter_upwards [step_nonnegative W ho hb hc hn s hs f (hf.mono fun _ hx => hx.1),
    step_upper_bound W ho hb hc hn s hs f 1 zero_le_one (hf.mono fun _ hx => hx.2)] with x hx hy
  exact ⟨hx, hy⟩

theorem step_ae_norm_le (s : ℝ) (hs : 0 < s) (f : ScalarL2 W) (c : ℝ) (hc0 : 0 ≤ c)
    (hf : ∀ᵐ x ∂W.measure, ‖f x‖ ≤ c) :
    ∀ᵐ x ∂W.measure, ‖step W s hs f x‖ ≤ c := by
  have hlo : ∀ᵐ x ∂W.measure, -c ≤ f x := by
    filter_upwards [hf] with x hx
    exact (abs_le.mp (by simpa only [Real.norm_eq_abs] using hx)).1
  have hhi : ∀ᵐ x ∂W.measure, f x ≤ c := by
    filter_upwards [hf] with x hx
    exact (abs_le.mp (by simpa only [Real.norm_eq_abs] using hx)).2
  filter_upwards [step_lower_bound W ho hb hc hn s hs f (-c) (neg_nonpos.mpr hc0) hlo,
    step_upper_bound W ho hb hc hn s hs f c hc0 hhi] with x hx hy
  rw [Real.norm_eq_abs]
  exact abs_le.mpr ⟨hx, hy⟩

theorem step_eLpNorm_top_le (s : ℝ) (hs : 0 < s) (f : ScalarL2 W)
    (hf : MemLp f (⊤ : ENNReal) W.measure) :
    eLpNorm (step W s hs f) (⊤ : ENNReal) W.measure ≤ eLpNorm f (⊤ : ENNReal) W.measure := by
  have hfin : eLpNormEssSup f W.measure ≠ ⊤ := by
    simpa only [eLpNorm_exponent_top] using hf.2.ne
  have hbound : ∀ᵐ x ∂W.measure, ‖f x‖ ≤ (eLpNormEssSup f W.measure).toReal := by
    filter_upwards [ae_le_eLpNormEssSup (f := ⇑f)] with x hx
    simpa using ENNReal.toReal_mono hfin hx
  have hout := step_ae_norm_le W ho hb hc hn s hs f _ ENNReal.toReal_nonneg hbound
  simpa only [eLpNorm_exponent_top, ENNReal.ofReal_toReal hfin] using eLpNormEssSup_le_of_ae_bound hout

theorem step_memLp_top (s : ℝ) (hs : 0 < s) (f : ScalarL2 W)
    (hf : MemLp f (⊤ : ENNReal) W.measure) : MemLp (step W s hs f) (⊤ : ENNReal) W.measure :=
  ⟨Lp.aestronglyMeasurable _, (step_eLpNorm_top_le W ho hb hc hn s hs f hf).trans_lt hf.2⟩

end HotSpots.Dirichlet
