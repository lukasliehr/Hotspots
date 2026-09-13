import HotSpots.Foundations.GaussianUpperBound

/-! The exact upper asymptotic and its conditional assembly with the lower
construction. The lower existence conclusion is not assumed elsewhere. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology
namespace HotSpots.GaussianUpper

theorem accuracy_parameter {η : ℝ} (hη : 0 < η) :
    ∃ c : ℝ, 1 < c ∧ Real.exp (c / 2) = Real.sqrt (Real.exp 1) + η / 2 := by
  let L := Real.sqrt (Real.exp 1)
  have hL : 0 < L := Real.sqrt_pos.2 (Real.exp_pos 1)
  have hp : 0 < η / (2 * L) := div_pos hη (by positivity)
  have hlog : 0 < Real.log (1 + η / (2 * L)) := Real.log_pos (by linarith)
  refine ⟨1 + 2 * Real.log (1 + η / (2 * L)), by linarith, ?_⟩
  rw [show (1 + 2 * Real.log (1 + η / (2 * L))) / 2 =
    1 / 2 + Real.log (1 + η / (2 * L)) by ring, Real.exp_add,
    Real.exp_half, Real.exp_log (by linarith)]
  change L * (1 + η / (2 * L)) = L + η / 2
  field_simp
  <;> ring

theorem eventually_upper {η : ℝ} (hη : 0 < η) :
    ∀ᶠ d : ℕ in atTop, C_cvx d < Real.sqrt (Real.exp 1) + η := by
  obtain ⟨c, hc, he⟩ := accuracy_parameter hη
  have hlt : Real.exp (c / 2) < Real.sqrt (Real.exp 1) + η := by rw [he]; linarith
  filter_upwards [eventually_supremum_bounds hc,
    (bound_tendsto hc).eventually (eventually_lt_nhds hlt)] with d hd hb
  exact hd.2.2.trans_lt hb

theorem eventually_nonempty_bddAbove :
    ∀ᶠ d : ℕ in atTop, (convexHotSpotsRatios d).Nonempty ∧ BddAbove (convexHotSpotsRatios d) := by
  filter_upwards [eventually_supremum_bounds (show (1 : ℝ) < 2 by norm_num),
    eventually_gt_atTop 0] with d hd hp
  exact ⟨convexHotSpotsRatios_nonempty hp, hd.1⟩

theorem limit_of_lower_conclusion
    (hlower : ∀ η : ℝ, 0 < η →
      ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
        ∃ (K : Set (Space d)) (μ₁ : ℝ) (u : Space d → ℝ),
          IsBoundedConvexDomain K ∧
          IsSimpleFirstNeumannEigenfunction K μ₁ u ∧
          ContinuousOn u (closure K) ∧
          HS K u > Real.sqrt (Real.exp 1) - η) :
    Tendsto C_cvx atTop (𝓝 (Real.sqrt (Real.exp 1))) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨d₀, hd₀⟩ := hlower (Real.sqrt (Real.exp 1) - a) (sub_pos.mpr ha)
    filter_upwards [eventually_ge_atTop d₀, eventually_nonempty_bddAbove] with d hd hb
    obtain ⟨K, μ, u, hK, hu, hcont, hratio⟩ := hd₀ d hd
    have hmem : HS K u ∈ convexHotSpotsRatios d := ⟨K, μ, u, hK, hu.1, hcont, rfl⟩
    have hle : HS K u ≤ C_cvx d := le_csSup hb.2 hmem
    linarith
  · intro b hb
    simpa only [add_sub_cancel] using eventually_upper (sub_pos.mpr hb)

end HotSpots.GaussianUpper
