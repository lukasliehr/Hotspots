import HotSpots.Wings.SpectralLimit.CompactFormSubsequence
import HotSpots.Spectrum.Forms.WeightedMeanZeroRayleigh
import HotSpots.Sobolev.WeakGradient.L2IntegralEstimates

/-! Strong scalar compactness with actual weak graph membership, the energy
lower bound, and preservation of asymptotic probability moments. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Metric
open scoped Topology

namespace HotSpots.WeightedSobolev

variable {d : ℕ} {D : Set (Space d)} (W : Weight D) (ho : IsOpen D)
  (hc : IsCompactOperator (scalarMap W))
  (s : CompactSpectrum.OrderedData (Variational.resolvent (scalarMap W)))

include ho hc s

theorem compact_scalar_energy_limit (F : ℕ → graph W) {b : ℕ → ℝ} {L : ℝ}
    (hb : Tendsto b atTop (𝓝 L))
    (hscalar : IsBoundedUnder (· ≤ ·) atTop (fun j => ‖scalarMap W (F j)‖ ^ 2))
    (henergy : ∀ᶠ j in atTop, energy W (F j) (F j) ≤ b j) :
    ∃ f : graph W, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun j => scalarMap W (F (φ j))) atTop (𝓝 (scalarMap W f)) ∧
      energy W f f ≤ L := by
  obtain ⟨A, hA⟩ := hscalar.bddAbove_range
  have hEb : IsBoundedUnder (· ≤ ·) atTop (fun j => energy W (F j) (F j)) := by
    refine ⟨L + 1, ?_⟩
    change ∀ᶠ j in atTop, energy W (F j) (F j) ≤ L + 1
    filter_upwards [henergy, hb.eventually (gt_mem_nhds (by linarith : L < L + 1))] with j hj hbj
    exact hj.trans hbj.le
  obtain ⟨B, hB⟩ := hEb.bddAbove_range
  have hbound (j : ℕ) : ‖F j‖ ≤ Real.sqrt (A + B) := by
    have hnorm : ‖F j‖ ^ 2 = ‖scalarMap W (F j)‖ ^ 2 + energy W (F j) (F j) := by
      simpa only [real_inner_self_eq_norm_sq] using graph_inner W (F j) (F j)
    have hsq : ‖F j‖ ^ 2 ≤ A + B := by
      rw [hnorm]
      exact add_le_add (hA (mem_range_self j)) (hB (mem_range_self j))
    apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
    rwa [Real.sq_sqrt ((sq_nonneg _).trans hsq)]
  obtain ⟨f, φ, hφ, hf, hE, hle⟩ := Variational.compact_scalar_subsequence (scalarMap W)
    (scalarMap_norm_le_one W) (scalarMap_injective W ho) hc s F hbound
  simp only [variational_energy] at hE hle
  refine ⟨f, φ, hφ, hf, hle.trans ?_⟩
  exact le_of_tendsto_of_tendsto hE (hb.comp hφ.tendsto_atTop)
    (hφ.tendsto_atTop.eventually henergy)

variable [IsProbabilityMeasure W.measure]

theorem compact_unit_mean_limit (F : ℕ → graph W) {b : ℕ → ℝ} {L : ℝ}
    (hb : Tendsto b atTop (𝓝 L))
    (hunit : Tendsto (fun j => ‖scalarMap W (F j)‖ ^ 2) atTop (𝓝 1))
    (hmean : Tendsto (fun j => ∫ x, scalarMap W (F j) x ∂W.measure) atTop (𝓝 0))
    (henergy : ∀ᶠ j in atTop, energy W (F j) (F j) ≤ b j) :
    ∃ f : graph W, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun j => scalarMap W (F (φ j))) atTop (𝓝 (scalarMap W f)) ∧
      ‖scalarMap W f‖ = 1 ∧ (∫ x, scalarMap W f x ∂W.measure) = 0 ∧ energy W f f ≤ L := by
  have hs : IsBoundedUnder (· ≤ ·) atTop (fun j => ‖scalarMap W (F j)‖ ^ 2) :=
    ⟨2, (hunit.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2))).mono fun _ h => h.le⟩
  obtain ⟨f, φ, hφ, hf, he⟩ := compact_scalar_energy_limit W ho hc s F hb hs henergy
  have hsq : ‖scalarMap W f‖ ^ 2 = 1 :=
    tendsto_nhds_unique (hf.norm.pow 2) (hunit.comp hφ.tendsto_atTop)
  refine ⟨f, φ, hφ, hf, ?_, ?_, he⟩
  · nlinarith [norm_nonneg (scalarMap W f)]
  · exact tendsto_nhds_unique (L2Estimates.mean_tendsto hf) (hmean.comp hφ.tendsto_atTop)

end HotSpots.WeightedSobolev
