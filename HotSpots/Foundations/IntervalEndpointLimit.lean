import HotSpots.Definitions

/-! Integrable moments converge when a positive lower interval endpoint
tends to zero. No value or regularity at zero is used. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology

namespace HotSpots.RealLine

def endpointSequence (R : ℝ) (j : ℕ) : ℝ := R / 2 * (1 / ((j : ℝ) + 1))

theorem endpointSequence_pos {R : ℝ} (hR : 0 < R) (j : ℕ) : 0 < endpointSequence R j := by
  unfold endpointSequence
  positivity

theorem endpointSequence_lt {R : ℝ} (hR : 0 < R) (j : ℕ) : endpointSequence R j < R := by
  have hi : (1 : ℝ) / ((j : ℝ) + 1) ≤ 1 := by
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < (j : ℝ) + 1)).mpr
    norm_num
  have hm := mul_le_mul_of_nonneg_left hi (le_of_lt (half_pos hR))
  unfold endpointSequence
  nlinarith only [hm, hR]

theorem endpointSequence_tendsto (R : ℝ) : Tendsto (endpointSequence R) atTop (𝓝 0) := by
  unfold endpointSequence
  have ht := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (R / 2)
  simpa only [mul_zero] using ht

theorem integral_Ioo_endpoint_tendsto {R : ℝ} {ε : ℕ → ℝ}
    (hε : ∀ j, 0 ≤ ε j) (ht : Tendsto ε atTop (𝓝 0)) {F : ℝ → ℝ}
    (hF : Integrable F (volume.restrict (Ioo 0 R))) :
    Tendsto (fun j => ∫ x in Ioo (ε j) R, F x) atTop (𝓝 (∫ x in Ioo 0 R, F x)) := by
  have hi := tendsto_integral_of_dominated_convergence (μ := volume.restrict (Ioo 0 R))
    (F := fun j x => (Ioo (ε j) R).indicator F x) (f := F) (fun x => ‖F x‖)
    (fun _ => hF.aestronglyMeasurable.indicator measurableSet_Ioo) hF.norm
    (fun j => by
      filter_upwards [] with x
      by_cases hx : x ∈ Ioo (ε j) R
      · simp only [indicator_of_mem hx, le_refl]
      · simp only [indicator_of_notMem hx, norm_zero, norm_nonneg])
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      apply tendsto_const_nhds.congr'
      filter_upwards [ht.eventually (gt_mem_nhds hx.1)] with j hj
      exact (indicator_of_mem (show x ∈ Ioo (ε j) R from ⟨hj, hx.2⟩) F).symm)
  have he (j : ℕ) : (∫ x in Ioo 0 R, (Ioo (ε j) R).indicator F x) = ∫ x in Ioo (ε j) R, F x := by
    rw [integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
      inter_eq_left.mpr (show Ioo (ε j) R ⊆ Ioo 0 R from fun _ hx => ⟨(hε j).trans_lt hx.1, hx.2⟩)]
  simpa only [he] using hi

end HotSpots.RealLine
