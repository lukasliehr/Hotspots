import HotSpots.Foundations.DirichletStepBounds
import HotSpots.Foundations.FormEulerLimit
import HotSpots.Foundations.LpClosedOrder

/-! The actual compact-test Dirichlet heat flow inherits positivity and essential
supremum bounds from its strongly convergent Euler resolvents. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology NNReal

namespace HotSpots.Dirichlet

open WeightedSobolev

variable {d : ℕ} {D : Set (Space d)} (W : Weight D) (hd : 0 < d)
  (ho : IsOpen D) (hb : Bornology.IsBounded D) (hc : Convex ℝ D) (hn : D.Nonempty)

def heat (t : ℝ≥0) : ScalarL2 W →L[ℝ] ScalarL2 W :=
  Variational.heatOperator (V := space W) (H := ScalarL2 W) (inclusion W)
    (spectrum W hd ho hb hc hn) (inclusion_norm_le_one W) t

theorem heat_zero : heat W hd ho hb hc hn 0 = ContinuousLinearMap.id ℝ _ :=
  Variational.heatOperator_zero (V := space W) (H := ScalarL2 W) _ _ _

theorem heat_euler_tendsto (t : ℝ≥0) (ht : 0 < t) (f : ScalarL2 W) :
    Tendsto (fun j => Variational.eulerApprox (V := space W) (H := ScalarL2 W)
      (inclusion W) (inclusion_norm_le_one W) t ht j f)
      atTop (𝓝 (heat W hd ho hb hc hn t f)) :=
  Variational.eulerApprox_tendsto (V := space W) (H := ScalarL2 W) _ _ _ _ _ _

theorem heat_nonnegative (t : ℝ≥0) (f : ScalarL2 W)
    (hf : ∀ᵐ x ∂W.measure, 0 ≤ f x) :
    ∀ᵐ x ∂W.measure, 0 ≤ heat W hd ho hb hc hn t f x := by
  rcases eq_or_lt_of_le (show (0 : ℝ≥0) ≤ t from bot_le) with ht | ht
  · subst t
    simpa only [heat_zero, ContinuousLinearMap.id_apply] using hf
  · apply OrderL2.nonneg_of_tendsto (heat_euler_tendsto W hd ho hb hc hn t ht f)
    intro j
    exact OrderL2.ae_mem_iterate
      (step W ((t : ℝ) / (j + 1)) (div_pos ht (by positivity))) (Ici 0)
      (fun g hg => step_nonnegative W ho hb hc hn _ _ g hg) f hf (j + 1)

theorem heat_order (t : ℝ≥0) (f g : ScalarL2 W)
    (hfg : ∀ᵐ x ∂W.measure, f x ≤ g x) :
    ∀ᵐ x ∂W.measure, heat W hd ho hb hc hn t f x ≤ heat W hd ho hb hc hn t g x := by
  have hdiff : ∀ᵐ x ∂W.measure, 0 ≤ (g - f) x := by
    filter_upwards [hfg, Lp.coeFn_sub g f] with x hx hsub
    rw [hsub, Pi.sub_apply]
    exact sub_nonneg.mpr hx
  have hout := heat_nonnegative W hd ho hb hc hn t (g - f) hdiff
  rw [map_sub] at hout
  filter_upwards [hout, Lp.coeFn_sub (heat W hd ho hb hc hn t g)
    (heat W hd ho hb hc hn t f)] with x hx hs
  rw [hs, Pi.sub_apply] at hx
  exact sub_nonneg.mp hx

theorem heat_ae_norm_le (t : ℝ≥0) (f : ScalarL2 W) (c : ℝ) (hc0 : 0 ≤ c)
    (hf : ∀ᵐ x ∂W.measure, ‖f x‖ ≤ c) :
    ∀ᵐ x ∂W.measure, ‖heat W hd ho hb hc hn t f x‖ ≤ c := by
  rcases eq_or_lt_of_le (show (0 : ℝ≥0) ≤ t from bot_le) with ht | ht
  · subst t
    simpa only [heat_zero, ContinuousLinearMap.id_apply] using hf
  · apply OrderL2.norm_bound_of_tendsto (heat_euler_tendsto W hd ho hb hc hn t ht f) c
    intro j
    exact OrderL2.ae_mem_iterate
      (step W ((t : ℝ) / (j + 1)) (div_pos ht (by positivity))) {x | ‖x‖ ≤ c}
      (fun g hg => step_ae_norm_le W ho hb hc hn _ _ g c hc0 hg) f hf (j + 1)

theorem heat_eLpNorm_top_le (t : ℝ≥0) (f : ScalarL2 W)
    (hf : MemLp f (⊤ : ENNReal) W.measure) :
    eLpNorm (heat W hd ho hb hc hn t f) (⊤ : ENNReal) W.measure ≤ eLpNorm f (⊤ : ENNReal) W.measure := by
  have hfin : eLpNormEssSup f W.measure ≠ ⊤ := by
    simpa only [eLpNorm_exponent_top] using hf.2.ne
  have hbound : ∀ᵐ x ∂W.measure, ‖f x‖ ≤ (eLpNormEssSup f W.measure).toReal := by
    filter_upwards [ae_le_eLpNormEssSup (f := ⇑f)] with x hx
    simpa using ENNReal.toReal_mono hfin hx
  have hout := heat_ae_norm_le W hd ho hb hc hn t f _ ENNReal.toReal_nonneg hbound
  simpa only [eLpNorm_exponent_top, ENNReal.ofReal_toReal hfin] using eLpNormEssSup_le_of_ae_bound hout

theorem heat_memLp_top (t : ℝ≥0) (f : ScalarL2 W)
    (hf : MemLp f (⊤ : ENNReal) W.measure) : MemLp (heat W hd ho hb hc hn t f) (⊤ : ENNReal) W.measure :=
  ⟨Lp.aestronglyMeasurable _, (heat_eLpNorm_top_le W hd ho hb hc hn t f hf).trans_lt hf.2⟩

theorem heat_unit_interval (t : ℝ≥0) (f : ScalarL2 W)
    (hf : ∀ᵐ x ∂W.measure, f x ∈ Icc 0 1) :
    ∀ᵐ x ∂W.measure, heat W hd ho hb hc hn t f x ∈ Icc 0 1 := by
  rcases eq_or_lt_of_le (show (0 : ℝ≥0) ≤ t from bot_le) with ht | ht
  · subst t
    simpa only [heat_zero, ContinuousLinearMap.id_apply] using hf
  · apply OrderL2.ae_mem_of_tendsto (heat_euler_tendsto W hd ho hb hc hn t ht f) isClosed_Icc
    intro j
    exact OrderL2.ae_mem_iterate
      (step W ((t : ℝ) / (j + 1)) (div_pos ht (by positivity))) (Icc 0 1)
      (fun g hg => step_unit_interval W ho hb hc hn _ _ g hg) f hf (j + 1)

theorem heat_one_bounds [IsFiniteMeasure (volume.restrict (D))] (t : ℝ≥0) :
    ∀ᵐ x ∂W.measure, heat W hd ho hb hc hn t (FiniteMean.oneL2 W.measure) x ∈ Icc 0 1 := by
  apply heat_unit_interval W hd ho hb hc hn t
  filter_upwards [FiniteMean.oneL2_ae W.measure] with x hx
  rw [hx]
  exact ⟨zero_le_one, le_rfl⟩

end HotSpots.Dirichlet
