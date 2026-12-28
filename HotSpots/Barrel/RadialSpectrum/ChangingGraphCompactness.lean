import HotSpots.Barrel.RadialSpectrum.WeightedCompactUnitLimit
import HotSpots.Sobolev.WeakGradient.ChangingDensityLimits

/-! Compactness of actual base weak pairs under uniformly changing densities.
The fixed graph and its energy are recovered from quantitative comparisons. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal

namespace HotSpots.WeightedSobolev

variable {d : ℕ} {D : Set (Space d)} (W : Weight D) [IsProbabilityMeasure W.measure]
  (r : ℕ → Space d → ℝ≥0) (hr : ∀ j, AEMeasurable (r j) W.measure)
  {δ : ℕ → ℝ} (hd : Tendsto δ atTop (𝓝 0))
  (hclose : ∀ j, 0 ≤ δ j ∧ δ j ≤ 1 / 2 ∧ ∀ᵐ x ∂W.measure, |(r j x : ℝ) - 1| ≤ δ j)
  (F : ℕ → graph W)
  (hs : ∀ j, (∫ x, scalarMap W (F j) x ^ 2 ∂DensityPerturbation.measure (μ := W.measure) (r j)) ≤ 1)

include hr hclose hs in
theorem changing_graph_scalar_bound (j : ℕ) : ‖scalarMap W (F j)‖ ^ 2 ≤ 2 := by
  have h := (DensityPerturbation.l2_square_comparison (r j) (hr j) (hclose j).1
    (hclose j).2.2 (scalarMap W (F j))).1
  simp only [Real.norm_eq_abs, sq_abs] at h
  have hm := mul_le_mul_of_nonneg_right (hclose j).2.1 (sq_nonneg ‖scalarMap W (F j)‖)
  linarith [hs j]

include hr hd hclose hs in
theorem changing_graph_scalar_limits
    (hu : Tendsto (fun j => ∫ x, scalarMap W (F j) x ^ 2
      ∂DensityPerturbation.measure (μ := W.measure) (r j)) atTop (𝓝 1))
    (hm : Tendsto (fun j => ∫ x, scalarMap W (F j) x
      ∂DensityPerturbation.measure (μ := W.measure) (r j)) atTop (𝓝 0)) :
    Tendsto (fun j => ‖scalarMap W (F j)‖ ^ 2) atTop (𝓝 1) ∧
    Tendsto (fun j => ∫ x, scalarMap W (F j) x ∂W.measure) atTop (𝓝 0) := by
  have hbound := changing_graph_scalar_bound W r hr hclose F hs
  have hnorm (j : ℕ) : ‖scalarMap W (F j)‖ ≤ 2 := by
    nlinarith [hbound j, norm_nonneg (scalarMap W (F j))]
  have hsq : Tendsto (fun j => (∫ x, scalarMap W (F j) x ^ 2
      ∂DensityPerturbation.measure (μ := W.measure) (r j)) - ‖scalarMap W (F j)‖ ^ 2)
      atTop (𝓝 0) := by
    apply squeeze_zero_norm' (a := fun j => δ j * 2)
    · apply Eventually.of_forall
      intro j
      have h := DensityPerturbation.pairing_error (r j) (hr j) (hclose j).1
        (hclose j).2.2 (scalarMap W (F j)) (scalarMap W (F j))
      simp only [← pow_two] at h
      have hn : (∫ x, scalarMap W (F j) x ^ 2 ∂W.measure) = ‖scalarMap W (F j)‖ ^ 2 := by
        simpa only [Real.norm_eq_abs, sq_abs] using (BoundedWeight.l2_norm_sq_integral (scalarMap W (F j))).symm
      rw [hn] at h
      have h' : |(∫ x, scalarMap W (F j) x ^ 2
          ∂DensityPerturbation.measure (μ := W.measure) (r j)) - ‖scalarMap W (F j)‖ ^ 2| ≤ δ j * 2 := by
        calc
          _ ≤ δ j * ‖scalarMap W (F j)‖ * ‖scalarMap W (F j)‖ := h
          _ = δ j * ‖scalarMap W (F j)‖ ^ 2 := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (hbound j) (hclose j).1
      exact h'
    · simpa only [zero_mul] using hd.mul_const 2
  have hmn : Tendsto (fun j => (∫ x, scalarMap W (F j) x
      ∂DensityPerturbation.measure (μ := W.measure) (r j)) - ∫ x, scalarMap W (F j) x ∂W.measure)
      atTop (𝓝 0) := by
    apply squeeze_zero_norm' (a := fun j => δ j * 2)
    · exact Eventually.of_forall fun j =>
        (DensityPerturbation.mean_error (r j) (hr j) (hclose j).1 (hclose j).2.2
          (scalarMap W (F j))).trans (mul_le_mul_of_nonneg_left (hnorm j) (hclose j).1)
    · simpa only [zero_mul] using hd.mul_const 2
  constructor
  · simpa only [sub_sub_cancel, sub_zero] using hu.sub hsq
  · simpa only [sub_sub_cancel, sub_zero] using hm.sub hmn

include hr hclose in
theorem changing_graph_energy_bound {b : ℕ → ℝ}
    (hE : ∀ j, (∫ x, ‖gradientMap W (F j) x‖ ^ 2
      ∂DensityPerturbation.measure (μ := W.measure) (r j)) ≤ b j) (j : ℕ) :
    energy W (F j) (F j) ≤ b j / (1 - δ j) := by
  have h := (DensityPerturbation.l2_square_comparison (r j) (hr j) (hclose j).1
    (hclose j).2.2 (gradientMap W (F j))).1
  change inner ℝ (gradientMap W (F j)) (gradientMap W (F j)) ≤ _
  rw [real_inner_self_eq_norm_sq]
  apply (le_div_iff₀ (by linarith [(hclose j).2.1] : 0 < 1 - δ j)).mpr
  simpa only [mul_comm] using h.trans (hE j)

include hr hd hclose hs in
theorem changing_graph_compact_unit (ho : IsOpen D) (hc : IsCompactOperator (scalarMap W))
    (s : CompactSpectrum.OrderedData (Variational.resolvent (scalarMap W)))
    (hu : Tendsto (fun j => ∫ x, scalarMap W (F j) x ^ 2
      ∂DensityPerturbation.measure (μ := W.measure) (r j)) atTop (𝓝 1))
    (hm : Tendsto (fun j => ∫ x, scalarMap W (F j) x
      ∂DensityPerturbation.measure (μ := W.measure) (r j)) atTop (𝓝 0))
    {b : ℕ → ℝ} {L : ℝ} (hb : Tendsto b atTop (𝓝 L))
    (hE : ∀ j, (∫ x, ‖gradientMap W (F j) x‖ ^ 2
      ∂DensityPerturbation.measure (μ := W.measure) (r j)) ≤ b j) :
    ∃ f : graph W, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun j => scalarMap W (F (φ j))) atTop (𝓝 (scalarMap W f)) ∧
      ‖scalarMap W f‖ = 1 ∧ (∫ x, scalarMap W f x ∂W.measure) = 0 ∧ energy W f f ≤ L := by
  obtain ⟨hunit, hmean⟩ := changing_graph_scalar_limits W r hr hd hclose F hs hu hm
  have hlim : Tendsto (fun j => b j / (1 - δ j)) atTop (𝓝 L) := by
    have ht := hb.div (tendsto_const_nhds.sub hd) (by norm_num : (1 : ℝ) - 0 ≠ 0)
    change Tendsto (fun j => b j / (1 - δ j)) atTop (𝓝 (L / (1 - 0))) at ht
    simpa only [sub_zero, div_one] using ht
  exact compact_unit_mean_limit W ho hc s F hlim hunit hmean
    (Eventually.of_forall (changing_graph_energy_bound W r hr hclose F hE))

end HotSpots.WeightedSobolev
