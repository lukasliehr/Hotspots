import HotSpots.Heat.Semigroup.NeumannStepOrder

/-! Constant barriers give all a.e. interval bounds and the essential
supremum contraction for the constructed Neumann resolvents. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.OrderL2

theorem smul_one_ae {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ] (c : ℝ) :
    c • FiniteMean.oneL2 μ =ᵐ[μ] fun _ => c := by
  filter_upwards [Lp.coeFn_smul c (FiniteMean.oneL2 μ), FiniteMean.oneL2_ae μ] with x hx h1
  rw [hx, Pi.smul_apply, smul_eq_mul, h1, mul_one]

end HotSpots.OrderL2

namespace HotSpots.WeightedSobolev

variable {d : ℕ} {K : Set (Space d)}
variable (W : Weight K) (ho : IsOpen K) (hb : Bornology.IsBounded K) (hc : Convex ℝ K) (hn : K.Nonempty)
include ho hb hc hn

theorem neumannStep_lower_bound (s : ℝ) (hs : 0 < s) (f : ScalarL2 W) (a : ℝ)
    (hf : ∀ᵐ x ∂W.measure, a ≤ f x) : ∀ᵐ x ∂W.measure, a ≤ neumannStep W s hs f x := by
  let : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hb.measure_lt_top (μ := volume)⟩
  have hca := OrderL2.smul_one_ae W.measure a
  have hbound : ∀ᵐ x ∂W.measure, (a • FiniteMean.oneL2 W.measure) x ≤ f x := by
    filter_upwards [hca, hf] with x hx hfx
    rwa [hx]
  have h := neumannStep_order W ho hb hc hn s hs (a • FiniteMean.oneL2 W.measure) f hbound
  rw [neumannStep_constant W ho hn s hs a] at h
  filter_upwards [h, hca] with x hx hax
  rwa [hax] at hx

theorem neumannStep_upper_bound (s : ℝ) (hs : 0 < s) (f : ScalarL2 W) (b : ℝ)
    (hf : ∀ᵐ x ∂W.measure, f x ≤ b) : ∀ᵐ x ∂W.measure, neumannStep W s hs f x ≤ b := by
  let : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hb.measure_lt_top (μ := volume)⟩
  have hcb := OrderL2.smul_one_ae W.measure b
  have hbound : ∀ᵐ x ∂W.measure, f x ≤ (b • FiniteMean.oneL2 W.measure) x := by
    filter_upwards [hcb, hf] with x hx hfx
    rwa [hx]
  have h := neumannStep_order W ho hb hc hn s hs f (b • FiniteMean.oneL2 W.measure) hbound
  rw [neumannStep_constant W ho hn s hs b] at h
  filter_upwards [h, hcb] with x hx hbx
  rwa [hbx] at hx

theorem neumannStep_unit_interval (s : ℝ) (hs : 0 < s) (f : ScalarL2 W)
    (hf : ∀ᵐ x ∂W.measure, f x ∈ Icc 0 1) :
    ∀ᵐ x ∂W.measure, neumannStep W s hs f x ∈ Icc 0 1 := by
  filter_upwards [neumannStep_lower_bound W ho hb hc hn s hs f 0 (hf.mono fun _ hx => hx.1),
    neumannStep_upper_bound W ho hb hc hn s hs f 1 (hf.mono fun _ hx => hx.2)] with x hx hy
  exact ⟨hx, hy⟩

theorem neumannStep_ae_norm_le (s : ℝ) (hs : 0 < s) (f : ScalarL2 W) (B : ℝ)
    (hf : ∀ᵐ x ∂W.measure, ‖f x‖ ≤ B) :
    ∀ᵐ x ∂W.measure, ‖neumannStep W s hs f x‖ ≤ B := by
  have hlo : ∀ᵐ x ∂W.measure, -B ≤ f x := by
    filter_upwards [hf] with x hx
    exact (abs_le.mp (by simpa only [Real.norm_eq_abs] using hx)).1
  have hhi : ∀ᵐ x ∂W.measure, f x ≤ B := by
    filter_upwards [hf] with x hx
    exact (abs_le.mp (by simpa only [Real.norm_eq_abs] using hx)).2
  filter_upwards [neumannStep_lower_bound W ho hb hc hn s hs f (-B) hlo,
    neumannStep_upper_bound W ho hb hc hn s hs f B hhi] with x hx hy
  rw [Real.norm_eq_abs]
  exact abs_le.mpr ⟨hx, hy⟩

theorem neumannStep_eLpNorm_top_le (s : ℝ) (hs : 0 < s) (f : ScalarL2 W)
    (hf : MemLp f (⊤ : ENNReal) W.measure) :
    eLpNorm (neumannStep W s hs f) (⊤ : ENNReal) W.measure ≤ eLpNorm f (⊤ : ENNReal) W.measure := by
  have hfin : eLpNormEssSup f W.measure ≠ ⊤ := by
    simpa only [eLpNorm_exponent_top] using hf.2.ne
  have hbound : ∀ᵐ x ∂W.measure, ‖f x‖ ≤ (eLpNormEssSup f W.measure).toReal := by
    filter_upwards [ae_le_eLpNormEssSup (f := ⇑f)] with x hx
    simpa using ENNReal.toReal_mono hfin hx
  have hout := neumannStep_ae_norm_le W ho hb hc hn s hs f _ hbound
  simpa only [eLpNorm_exponent_top, ENNReal.ofReal_toReal hfin] using
    eLpNormEssSup_le_of_ae_bound hout

theorem neumannStep_memLp_top (s : ℝ) (hs : 0 < s) (f : ScalarL2 W)
    (hf : MemLp f (⊤ : ENNReal) W.measure) : MemLp (neumannStep W s hs f) (⊤ : ENNReal) W.measure :=
  ⟨Lp.aestronglyMeasurable _, (neumannStep_eLpNorm_top_le W ho hb hc hn s hs f hf).trans_lt hf.2⟩

end HotSpots.WeightedSobolev
