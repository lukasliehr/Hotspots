import HotSpots.Foundations.NeumannContinuousInitial

/-! Supremum-norm continuity at every nonnegative time and joint
space-time continuity of the actual continuous Neumann semigroup. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal

namespace HotSpots.WeightedSobolev
variable {d : ℕ} {D : Set (Space d)} (W : Weight D) (hd : 0 < d)
  (ho : IsOpen D) (hb : Bornology.IsBounded D) (hc : Convex ℝ D) (hn : D.Nonempty)
  {U : Space d → ℝ} {L : ℝ≥0} (hL : LipschitzOnWith L U D) (hUc : ConvexOn ℝ D U)
  (hw : ∀ᵐ x ∂volume.restrict D, (W.density x : ℝ) = Real.exp (-U x))
variable [CompactSpace (closure D)] [IsFiniteMeasure (volume.restrict D)]
local notation "T" => continuousNeumannHeat W hd ho hb hc hn hL hUc hw

theorem continuousNeumannHeat_difference (f : C(closure D, ℝ)) (s t : ℝ≥0) :
    ‖T t f - T s f‖ ≤ ‖T (t - s) f - f‖ + ‖T (s - t) f - f‖ := by
  rcases le_total s t with hst | hts
  · have he : T t f - T s f = T s (T (t - s) f - f) := by
      rw [map_sub, ← continuousNeumannHeat_semigroup, add_tsub_cancel_of_le hst]
    rw [he]
    exact (continuousNeumannHeat_norm_le W hd ho hb hc hn hL hUc hw s _).trans
      (le_add_of_nonneg_right (norm_nonneg _))
  · have he : T s f - T t f = T t (T (s - t) f - f) := by
      rw [map_sub, ← continuousNeumannHeat_semigroup, add_tsub_cancel_of_le hts]
    rw [norm_sub_rev, he]
    exact (continuousNeumannHeat_norm_le W hd ho hb hc hn hL hUc hw t _).trans
      (le_add_of_nonneg_left (norm_nonneg _))

theorem continuousNeumannHeat_continuous (f : C(closure D, ℝ)) :
    Continuous (fun t : ℝ≥0 => T t f) := by
  apply continuous_iff_continuousAt.mpr
  intro s
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hright : Tendsto (fun t : ℝ≥0 => t - s) (𝓝 s) (𝓝 (0 : ℝ≥0)) := by
    simpa only [tsub_self] using (show Continuous (fun t : ℝ≥0 => t - s) by fun_prop).tendsto s
  have hleft : Tendsto (fun t : ℝ≥0 => s - t) (𝓝 s) (𝓝 (0 : ℝ≥0)) := by
    simpa only [tsub_self] using (show Continuous (fun t : ℝ≥0 => s - t) by fun_prop).tendsto s
  have hr := (continuousNeumannHeat_tendsto_zero W hd ho hb hc hn hL hUc hw f).comp hright
  have hl := (continuousNeumannHeat_tendsto_zero W hd ho hb hc hn hL hUc hw f).comp hleft
  have hlim : Tendsto (fun t : ℝ≥0 => ‖T (t - s) f - f‖ + ‖T (s - t) f - f‖)
      (𝓝 s) (𝓝 (0 : ℝ)) := by
    simpa only [Function.comp_def, sub_self, norm_zero, zero_add] using!
      ((hr.sub_const f).norm).add ((hl.sub_const f).norm)
  exact squeeze_zero (fun _ => norm_nonneg _)
    (fun t => continuousNeumannHeat_difference W hd ho hb hc hn hL hUc hw f s t) hlim

theorem continuousNeumannHeat_joint (f : C(closure D, ℝ)) :
    Continuous (fun p : ℝ≥0 × closure D => T p.1 f p.2) :=
  ((continuousNeumannHeat_continuous W hd ho hb hc hn hL hUc hw f).comp continuous_fst).eval continuous_snd

end HotSpots.WeightedSobolev
