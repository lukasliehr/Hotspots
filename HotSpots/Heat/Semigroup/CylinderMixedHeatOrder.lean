import HotSpots.Heat.Semigroup.CylinderMixedStepBounds
import HotSpots.Heat.Semigroup.FormEulerLimit
import HotSpots.Heat.Semigroup.LpClosedOrder

/-! The actual mixed cylinder heat flow inherits positivity and essential
supremum bounds from its strongly convergent Euler resolvents. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology NNReal

namespace HotSpots.Cylinder

open WeightedSobolev

variable {n : ℕ} {A : ℝ} {B : Set (Space n)} (hA : 0 < A) (ho : IsOpen B)
  (hb : Bornology.IsBounded B) (hc : Convex ℝ B) (hn : B.Nonempty)
  (W : Weight (domain A B))

theorem mixedHeat_zero : mixedHeat hA ho hb hc hn W 0 = ContinuousLinearMap.id ℝ _ :=
  Variational.heatOperator_zero (V := mixedSpace hA ho hb hc hn W) (H := ScalarL2 W) _ _ _

theorem mixedHeat_euler_tendsto (t : ℝ≥0) (ht : 0 < t) (f : ScalarL2 W) :
    Tendsto (fun j => Variational.eulerApprox (V := mixedSpace hA ho hb hc hn W) (H := ScalarL2 W)
      (mixedInclusion hA ho hb hc hn W) (mixed_inclusion_norm_le_one hA ho hb hc hn W) t ht j f)
      atTop (𝓝 (mixedHeat hA ho hb hc hn W t f)) :=
  Variational.eulerApprox_tendsto (V := mixedSpace hA ho hb hc hn W) (H := ScalarL2 W) _ _ _ _ _ _

theorem mixedHeat_nonnegative (t : ℝ≥0) (f : ScalarL2 W)
    (hf : ∀ᵐ x ∂W.measure, 0 ≤ f x) :
    ∀ᵐ x ∂W.measure, 0 ≤ mixedHeat hA ho hb hc hn W t f x := by
  rcases eq_or_lt_of_le (show (0 : ℝ≥0) ≤ t from bot_le) with ht | ht
  · subst t
    simpa only [mixedHeat_zero, ContinuousLinearMap.id_apply] using hf
  · apply OrderL2.nonneg_of_tendsto (mixedHeat_euler_tendsto hA ho hb hc hn W t ht f)
    intro j
    exact OrderL2.ae_mem_iterate
      (mixedStep hA ho hb hc hn W ((t : ℝ) / (j + 1)) (div_pos ht (by positivity))) (Ici 0)
      (fun g hg => mixedStep_nonnegative hA ho hb hc hn W _ _ g hg) f hf (j + 1)

theorem mixedHeat_order (t : ℝ≥0) (f g : ScalarL2 W)
    (hfg : ∀ᵐ x ∂W.measure, f x ≤ g x) :
    ∀ᵐ x ∂W.measure, mixedHeat hA ho hb hc hn W t f x ≤ mixedHeat hA ho hb hc hn W t g x := by
  have hdiff : ∀ᵐ x ∂W.measure, 0 ≤ (g - f) x := by
    filter_upwards [hfg, Lp.coeFn_sub g f] with x hx hsub
    rw [hsub, Pi.sub_apply]
    exact sub_nonneg.mpr hx
  have hout := mixedHeat_nonnegative hA ho hb hc hn W t (g - f) hdiff
  rw [map_sub] at hout
  filter_upwards [hout, Lp.coeFn_sub (mixedHeat hA ho hb hc hn W t g)
    (mixedHeat hA ho hb hc hn W t f)] with x hx hs
  rw [hs, Pi.sub_apply] at hx
  exact sub_nonneg.mp hx

theorem mixedHeat_ae_norm_le (t : ℝ≥0) (f : ScalarL2 W) (c : ℝ) (hc0 : 0 ≤ c)
    (hf : ∀ᵐ x ∂W.measure, ‖f x‖ ≤ c) :
    ∀ᵐ x ∂W.measure, ‖mixedHeat hA ho hb hc hn W t f x‖ ≤ c := by
  rcases eq_or_lt_of_le (show (0 : ℝ≥0) ≤ t from bot_le) with ht | ht
  · subst t
    simpa only [mixedHeat_zero, ContinuousLinearMap.id_apply] using hf
  · apply OrderL2.norm_bound_of_tendsto (mixedHeat_euler_tendsto hA ho hb hc hn W t ht f) c
    intro j
    exact OrderL2.ae_mem_iterate
      (mixedStep hA ho hb hc hn W ((t : ℝ) / (j + 1)) (div_pos ht (by positivity))) {x | ‖x‖ ≤ c}
      (fun g hg => mixedStep_ae_norm_le hA ho hb hc hn W _ _ g c hc0 hg) f hf (j + 1)

theorem mixedHeat_eLpNorm_top_le (t : ℝ≥0) (f : ScalarL2 W)
    (hf : MemLp f (⊤ : ENNReal) W.measure) :
    eLpNorm (mixedHeat hA ho hb hc hn W t f) (⊤ : ENNReal) W.measure ≤ eLpNorm f (⊤ : ENNReal) W.measure := by
  have hfin : eLpNormEssSup f W.measure ≠ ⊤ := by
    simpa only [eLpNorm_exponent_top] using hf.2.ne
  have hbound : ∀ᵐ x ∂W.measure, ‖f x‖ ≤ (eLpNormEssSup f W.measure).toReal := by
    filter_upwards [ae_le_eLpNormEssSup (f := ⇑f)] with x hx
    simpa using ENNReal.toReal_mono hfin hx
  have hout := mixedHeat_ae_norm_le hA ho hb hc hn W t f _ ENNReal.toReal_nonneg hbound
  simpa only [eLpNorm_exponent_top, ENNReal.ofReal_toReal hfin] using eLpNormEssSup_le_of_ae_bound hout

theorem mixedHeat_memLp_top (t : ℝ≥0) (f : ScalarL2 W)
    (hf : MemLp f (⊤ : ENNReal) W.measure) : MemLp (mixedHeat hA ho hb hc hn W t f) (⊤ : ENNReal) W.measure :=
  ⟨Lp.aestronglyMeasurable _, (mixedHeat_eLpNorm_top_le hA ho hb hc hn W t f hf).trans_lt hf.2⟩

theorem mixedHeat_unit_interval (t : ℝ≥0) (f : ScalarL2 W)
    (hf : ∀ᵐ x ∂W.measure, f x ∈ Icc 0 1) :
    ∀ᵐ x ∂W.measure, mixedHeat hA ho hb hc hn W t f x ∈ Icc 0 1 := by
  rcases eq_or_lt_of_le (show (0 : ℝ≥0) ≤ t from bot_le) with ht | ht
  · subst t
    simpa only [mixedHeat_zero, ContinuousLinearMap.id_apply] using hf
  · apply OrderL2.ae_mem_of_tendsto (mixedHeat_euler_tendsto hA ho hb hc hn W t ht f) isClosed_Icc
    intro j
    exact OrderL2.ae_mem_iterate
      (mixedStep hA ho hb hc hn W ((t : ℝ) / (j + 1)) (div_pos ht (by positivity))) (Icc 0 1)
      (fun g hg => mixedStep_unit_interval hA ho hb hc hn W _ _ g hg) f hf (j + 1)

theorem mixedHeat_one_bounds [IsFiniteMeasure (volume.restrict (domain A B))] (t : ℝ≥0) :
    ∀ᵐ x ∂W.measure, mixedHeat hA ho hb hc hn W t (FiniteMean.oneL2 W.measure) x ∈ Icc 0 1 := by
  apply mixedHeat_unit_interval hA ho hb hc hn W t
  filter_upwards [FiniteMean.oneL2_ae W.measure] with x hx
  rw [hx]
  exact ⟨zero_le_one, le_rfl⟩

end HotSpots.Cylinder
