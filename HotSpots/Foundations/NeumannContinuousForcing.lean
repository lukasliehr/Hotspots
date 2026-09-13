import HotSpots.Foundations.NeumannContinuousJoint
import HotSpots.Foundations.BallTangentialOperator

/-! Continuous forcing and Duhamel for the actual closed-domain Neumann semigroup. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology NNReal
namespace HotSpots.WeightedSobolev
variable {d : ℕ} {D : Set (Space d)} (W : Weight D) (hd : 0 < d)
  (ho : IsOpen D) (hb : Bornology.IsBounded D) (hc : Convex ℝ D) (hn : D.Nonempty)
  {U : Space d → ℝ} {L : ℝ≥0} (hL : LipschitzOnWith L U D) (hUc : ConvexOn ℝ D U)
  (hw : ∀ᵐ x ∂volume.restrict D, (W.density x : ℝ) = Real.exp (-U x))
variable [CompactSpace (closure D)] [IsFiniteMeasure (volume.restrict D)]
local notation "P" => continuousNeumannHeat W hd ho hb hc hn hL hUc hw

theorem continuousNeumannHeat_apply_tendsto {α : Type*} {l : Filter α} {t : α → ℝ≥0} {t₀ : ℝ≥0}
    {f : α → C(closure D, ℝ)} {f₀ : C(closure D, ℝ)} (ht : Tendsto t l (𝓝 t₀)) (hf : Tendsto f l (𝓝 f₀)) :
    Tendsto (fun a => P (t a) (f a)) l (𝓝 (P t₀ f₀)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hlim : Tendsto (fun a => ‖f a - f₀‖ + ‖P (t a) f₀ - P t₀ f₀‖)
      l (𝓝 0) := by
    simpa only [add_zero, Function.comp_def] using (tendsto_iff_norm_sub_tendsto_zero.mp hf).add
      (tendsto_iff_norm_sub_tendsto_zero.mp ((continuousNeumannHeat_continuous W hd ho hb hc hn hL hUc hw f₀).continuousAt.tendsto.comp ht))
  apply squeeze_zero (fun _ => norm_nonneg _) _ hlim
  intro a
  calc
    _ ≤ ‖P (t a) (f a) - P (t a) f₀‖ +
        ‖P (t a) f₀ - P t₀ f₀‖ := by
      simpa only [dist_eq_norm] using dist_triangle
        (P (t a) (f a)) (P (t a) f₀) (P t₀ f₀)
    _ ≤ _ := by
      rw [← map_sub]
      exact add_le_add (continuousNeumannHeat_norm_le W hd ho hb hc hn hL hUc hw (t a) (f a - f₀)) le_rfl

theorem continuousNeumannHeat_action_continuous : Continuous (fun p : ℝ≥0 × C(closure D, ℝ) => P p.1 p.2) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  exact continuousNeumannHeat_apply_tendsto W hd ho hb hc hn hL hUc hw continuous_fst.continuousAt.tendsto continuous_snd.continuousAt.tendsto

theorem continuousNeumannHeat_convolution_continuous {F : ℝ → C(closure D, ℝ)} (hF : Continuous F) (T : ℝ) :
    Continuous (fun r => P (T - r).toNNReal (F r)) :=
  (continuousNeumannHeat_action_continuous W hd ho hb hc hn hL hUc hw).comp
    ((continuous_real_toNNReal.comp (continuous_const.sub continuous_id)).prodMk hF)

theorem continuousNeumannHeat_duhamel (u : ℝ → graph W) (V F : ℝ → C(closure D, ℝ))
    (hV : ∀ t, scalarMap W (u t) = closureInput W ho hb (V t)) (hF : Continuous F)
    {T : ℝ} (hT : 0 ≤ T)
    (hu : ∀ v : graph W, AbsolutelyContinuousOnInterval (fun r => inner ℝ (scalarMap W (u r)) (scalarMap W v)) 0 T)
    (hweak : ∀ v : graph W, ∀ᵐ r ∂volume, r ∈ uIcc 0 T →
      HasDerivAt (fun t => inner ℝ (scalarMap W (u t)) (scalarMap W v))
        (inner ℝ (closureInput W ho hb (F r)) (scalarMap W v) - energy W (u r) v) r) :
    V T = P T.toNNReal (V 0) + ∫ r in (0 : ℝ)..T, P (T - r).toNNReal (F r) := by
  have hFi : IntervalIntegrable (fun r => closureInput W ho hb (F r)) volume 0 T := ((closureInput W ho hb).continuous.comp hF).intervalIntegrable 0 T
  have hh := neumannHeat_time_dependent_duhamel W hd ho hb hc hn u
    (fun r => closureInput W ho hb (F r)) hT hFi hu hweak
  apply closureInput_injective W ho hb
  rw [map_add, continuousNeumannHeat_input]
  rw [hV T, hV 0] at hh
  rw [hh]
  congr 1
  rw [← (closureInput W ho hb).intervalIntegral_comp_comm
    ((continuousNeumannHeat_convolution_continuous W hd ho hb hc hn hL hUc hw hF T).intervalIntegrable 0 T)]
  apply intervalIntegral.integral_congr
  intro r _
  exact (continuousNeumannHeat_input W hd ho hb hc hn hL hUc hw (T - r).toNNReal (F r)).symm

end HotSpots.WeightedSobolev

