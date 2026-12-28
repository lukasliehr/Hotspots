import HotSpots.Spectrum.GroundState.LogEnergyInequality
import HotSpots.Sobolev.Compactness.WeightRestriction

/-! Uniform unweighted logarithmic energy on every region where a cutoff is one. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ContDiff

namespace HotSpots.LogEnergy

theorem logarithm_local_bound {d : ℕ} {K U : Set (Space d)}
    (W : WeightedSobolev.Weight K) (ho : IsOpen K) (hb : Bornology.IsBounded K)
    (hc : Convex ℝ K) (hn : K.Nonempty) {f : Space d → ℝ} {G : Space d → Space d}
    (hf : HasH1Gradient K f G) (hp : ∀ᵐ x ∂W.measure, 0 ≤ f x) {ν : ℝ} (hν : 0 ≤ ν)
    (heigen : ∀ (v : Space d → ℝ) (H : Space d → Space d), HasH1Gradient K v H →
      HasCompactSupport v → tsupport v ⊆ K →
        (∫ x, inner ℝ (G x) (H x) ∂W.measure) = ν * ∫ x, f x * v x ∂W.measure)
    {η : Space d → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η) (hs : tsupport η ⊆ K)
    (hU : MeasurableSet U) (hUK : U ⊆ K) (hηone : ∀ x ∈ U, η x = 1) {ε : ℝ} (hε : 0 < ε) :
    HasH1Gradient U (fun x => Real.log (f x + ε)) (fun x => (f x + ε)⁻¹ • G x) ∧
      (∫ x in U, ‖(f x + ε)⁻¹ • G x‖ ^ 2) ≤
        4 * ((W.upper : ℝ) / (W.lower : ℝ)) * ∫ x in K, ‖gradient η x‖ ^ 2 := by
  have hlog := hf.log_nonneg ho hb hc hn (W.ae_iff.mp hp) hε
  refine ⟨hlog.restrict hUK, ?_⟩
  obtain ⟨C, hC⟩ := hηc.exists_bound_of_continuous hη.continuous
  have hZ : MemLp (fun x => (η x * (f x + ε)⁻¹) • G x) 2 (volume.restrict K) := by
    simpa only [smul_smul] using L2Composition.bounded_smul_memLp
      hη.continuous.aestronglyMeasurable hlog.2.1 (Eventually.of_forall hC)
  have hY : MemLp (gradient η) 2 (volume.restrict K) := (hasH1Gradient_test hη hηc).2.1
  have he : (∫ x in U, ‖(f x + ε)⁻¹ • G x‖ ^ 2) =
      ∫ x in U, ‖(η x * (f x + ε)⁻¹) • G x‖ ^ 2 := by
    apply setIntegral_congr_fun hU
    intro x hx
    change ‖(f x + ε)⁻¹ • G x‖ ^ 2 = ‖(η x * (f x + ε)⁻¹) • G x‖ ^ 2
    rw [hηone x hx, one_mul]
  have hsub : (∫ x in U, ‖(f x + ε)⁻¹ • G x‖ ^ 2) ≤
      ∫ x in K, ‖(η x * (f x + ε)⁻¹) • G x‖ ^ 2 := by
    rw [he]
    exact integral_mono_measure (Measure.restrict_mono hUK le_rfl)
      (Eventually.of_forall fun x => sq_nonneg _) hZ.norm.integrable_sq
  have hlow : 0 < (W.lower : ℝ) := by exact_mod_cast W.lower_pos
  have htotal : (W.lower : ℝ) * (∫ x in U, ‖(f x + ε)⁻¹ • G x‖ ^ 2) ≤
      4 * ((W.upper : ℝ) * ∫ x in K, ‖gradient η x‖ ^ 2) := calc
    _ ≤ (W.lower : ℝ) * (∫ x in K, ‖(η x * (f x + ε)⁻¹) • G x‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hsub hlow.le
    _ ≤ ∫ x, ‖(η x * (f x + ε)⁻¹) • G x‖ ^ 2 ∂W.measure := W.integral_norm_sq_lower hZ
    _ ≤ 4 * ∫ x, ‖gradient η x‖ ^ 2 ∂W.measure :=
      localized_scaled_norm_bound W ho hb hc hn hf hp hν heigen hη hηc hs hε
    _ ≤ _ := mul_le_mul_of_nonneg_left (W.integral_norm_sq_upper hY) (by norm_num)
  calc
    _ ≤ (4 * ((W.upper : ℝ) * ∫ x in K, ‖gradient η x‖ ^ 2)) / (W.lower : ℝ) := by
      apply (le_div_iff₀ hlow).mpr
      rw [mul_comm]
      exact htotal
    _ = _ := by ring

end HotSpots.LogEnergy
