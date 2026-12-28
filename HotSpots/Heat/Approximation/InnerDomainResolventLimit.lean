import HotSpots.Heat.Approximation.InnerDomainResolventBasic
import HotSpots.Heat.Approximation.InnerDomainIntegralLimit
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated

/-! Strong convergence of the actual full Neumann resolvents under inner
exhaustion, without nestedness or differentiating a zero extension. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology

namespace HotSpots.InnerDomain
open WeightedSobolev

variable {d : ℕ} {D : Set (Space d)} (W : Weight D)
  {A : ℕ → Set (Space d)} (V : ∀ j, Weight (A j))
  (hA : ∀ j, MeasurableSet (A j)) (hAD : ∀ j, A j ⊆ D)
  (hμ : ∀ j, (V j).measure = W.measure.restrict (A j))
  (ho : IsOpen D)
  (hinner : ∀ S : Set (Space d), IsCompact S → S ⊆ D → ∀ᶠ j in atTop, S ⊆ A j)
  (h : ℝ) (hh : 0 < h) (f : ScalarL2 W)

include hAD ho hinner in
theorem weak_step_identify (u : graph W)
    (hw : HilbertWeak.WeakConverges
      (fun j => ambientScale W (Real.sqrt h) (zeroStep W (V j) (hA j) (hμ j) h hh f))
      (ambientScale W (Real.sqrt h) u.val)) : u = neumannStepLift W h hh f := by
  apply neumannStep_unique W h hh f u
  intro k
  have hl := hw (ambientScale W (Real.sqrt h) k.val)
  have hr := integral_inner_domains W ho V hA hμ hinner (L2.integrable_inner (𝕜 := ℝ) f (scalarMap W k))
  rw [← L2.inner_def f (scalarMap W k)] at hr
  have he : inner ℝ (ambientScale W (Real.sqrt h) u.val) (ambientScale W (Real.sqrt h) k.val) =
      inner ℝ f (scalarMap W k) := tendsto_nhds_unique hl (hr.congr' (Eventually.of_forall fun j =>
        (zeroStep_variational W (V j) (hA j) (hμ j) (hAD j) h hh f k).symm))
  rw [ambientScale_inner, Real.sq_sqrt hh.le] at he
  exact he

include hAD ho hinner in
theorem strong_step_of_weak (u : graph W)
    (hw : HilbertWeak.WeakConverges
      (fun j => ambientScale W (Real.sqrt h) (zeroStep W (V j) (hA j) (hμ j) h hh f))
      (ambientScale W (Real.sqrt h) u.val)) :
    Tendsto (fun j => ambientScale W (Real.sqrt h) (zeroStep W (V j) (hA j) (hμ j) h hh f))
      atTop (𝓝 (ambientScale W (Real.sqrt h) (neumannStepLift W h hh f).val)) := by
  have hu := weak_step_identify W V hA hAD hμ ho hinner h hh f u hw
  have huw := weak_unscale W (Real.sqrt_pos.mpr hh).ne' hw
  have ht := (huw.map (WithLp.fstL 2 ℝ (ScalarL2 W) (VectorL2 W))) f
  change Tendsto (fun j => inner ℝ (zeroStep W (V j) (hA j) (hμ j) h hh f).fst f)
    atTop (𝓝 (inner ℝ u.val.fst f)) at ht
  have he : inner ℝ u.val.fst f = ‖ambientScale W (Real.sqrt h) u.val‖ ^ 2 := by
    rw [hu, neumannStep_scaled_square, real_inner_comm]
    rfl
  rw [he] at ht
  simp only [← zeroStep_scaled_square] at ht
  have hn : Tendsto
      (fun j => ‖ambientScale W (Real.sqrt h) (zeroStep W (V j) (hA j) (hμ j) h hh f)‖)
      atTop (𝓝 ‖ambientScale W (Real.sqrt h) u.val‖) := by
    simpa only [Real.sqrt_sq (norm_nonneg _)] using ht.sqrt
  have hs := HilbertWeak.tendsto_of_weak_and_norm hw hn
  simpa only [hu] using hs

include hAD ho hinner in
theorem exists_strong_step_subsequence (hd : 0 < d) (hb : Bornology.IsBounded D)
    (hc : Convex ℝ D) (hn : D.Nonempty) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧
      Tendsto (fun j => ambientScale W (Real.sqrt h) (zeroStep W (V (ns j)) (hA (ns j)) (hμ (ns j)) h hh f))
        atTop (𝓝 (ambientScale W (Real.sqrt h) (neumannStepLift W h hh f).val)) := by
  obtain ⟨v, ns, hns, hw⟩ := ambient_weak_subsequence W hd ho hb hc hn
    (fun j => ambientScale W (Real.sqrt h) (zeroStep W (V j) (hA j) (hμ j) h hh f))
    (fun j => zeroStep_scaled_norm_le W (V j) (hA j) (hμ j) h hh f)
  let w := ambientScale W (Real.sqrt h)⁻¹ v
  have hw' : HilbertWeak.WeakConverges
      (fun j => zeroStep W (V (ns j)) (hA (ns j)) (hμ (ns j)) h hh f) w := by
    have ht := hw.map (ambientScale W (Real.sqrt h)⁻¹)
    simpa only [ambientScale_inv W (Real.sqrt h) (Real.sqrt_pos.mpr hh).ne'] using ht
  have hinner' (S : Set (Space d)) (hS : IsCompact S) (hSD : S ⊆ D) :
      ∀ᶠ j in atTop, S ⊆ A (ns j) := hns.tendsto_atTop.eventually (hinner S hS hSD)
  have hwmem : w ∈ graph W := inner_zero_graph_limit W (fun j => V (ns j))
    (fun j => hA (ns j)) (fun j => hAD (ns j)) (fun j => hμ (ns j)) hinner'
    (fun j => innerStep W (V (ns j)) (hμ (ns j)) h hh f) hw'
  let u : graph W := ⟨w, hwmem⟩
  have hrec : ambientScale W (Real.sqrt h) u.val = v := by
    have he := ambientScale_inv W ((Real.sqrt h)⁻¹) (inv_ne_zero (Real.sqrt_pos.mpr hh).ne') v
    simpa only [inv_inv] using he
  refine ⟨ns, hns, strong_step_of_weak W (fun j => V (ns j)) (fun j => hA (ns j))
    (fun j => hAD (ns j)) (fun j => hμ (ns j)) ho hinner' h hh f u ?_⟩
  simpa only [hrec] using hw

include hAD ho hinner in
theorem inner_resolvent_scaled_tendsto (hd : 0 < d) (hb : Bornology.IsBounded D)
    (hc : Convex ℝ D) (hn : D.Nonempty) :
    Tendsto (fun j => ambientScale W (Real.sqrt h) (zeroStep W (V j) (hA j) (hμ j) h hh f))
      atTop (𝓝 (ambientScale W (Real.sqrt h) (neumannStepLift W h hh f).val)) := by
  apply tendsto_of_subseq_tendsto
  intro e he
  have hinner' (S : Set (Space d)) (hS : IsCompact S) (hSD : S ⊆ D) :
      ∀ᶠ j in atTop, S ⊆ A (e j) := he.eventually (hinner S hS hSD)
  obtain ⟨ns, _, ht⟩ := exists_strong_step_subsequence W (fun j => V (e j))
    (fun j => hA (e j)) (fun j => hAD (e j)) (fun j => hμ (e j)) ho hinner' h hh f hd hb hc hn
  exact ⟨ns, ht⟩

include hAD ho hinner in
theorem inner_resolvent_energy_tendsto (hd : 0 < d) (hb : Bornology.IsBounded D)
    (hc : Convex ℝ D) (hn : D.Nonempty) :
    Tendsto (fun j =>
      ‖(zeroStep W (V j) (hA j) (hμ j) h hh f).fst - scalarMap W (neumannStepLift W h hh f)‖ ^ 2 +
        h * ‖(zeroStep W (V j) (hA j) (hμ j) h hh f).snd - gradientMap W (neumannStepLift W h hh f)‖ ^ 2)
      atTop (𝓝 0) := by
  have ht := ((inner_resolvent_scaled_tendsto W V hA hAD hμ ho hinner h hh f hd hb hc hn).sub_const
    (ambientScale W (Real.sqrt h) (neumannStepLift W h hh f).val)).norm.pow 2
  have he (j : ℕ) :
      ‖ambientScale W (Real.sqrt h) (zeroStep W (V j) (hA j) (hμ j) h hh f) -
        ambientScale W (Real.sqrt h) (neumannStepLift W h hh f).val‖ ^ 2 =
      ‖(zeroStep W (V j) (hA j) (hμ j) h hh f).fst - scalarMap W (neumannStepLift W h hh f)‖ ^ 2 +
        h * ‖(zeroStep W (V j) (hA j) (hμ j) h hh f).snd - gradientMap W (neumannStepLift W h hh f)‖ ^ 2 := by
    rw [← map_sub, ambientScale_norm_sq, Real.sq_sqrt hh.le]
    rfl
  simpa only [he, sub_self, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] using ht

end HotSpots.InnerDomain
