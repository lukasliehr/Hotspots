import HotSpots.Barrel.RadialSpectrum.BarrelProfileSlab
import HotSpots.Barrel.RadialSpectrum.BarrelRadialLimit

/-! Exact weighted Fubini on positive-radius slabs and passage to the
null radial endpoint for integrable product data. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace HotSpots.Barrel

theorem profile_slab_integral {k p : ℕ} (hp : 0 < p) (D : Set (Space k)) {ε : ℝ} (hε : 0 ≤ ε)
    (F : Space k × ℝ → ℝ) :
    (∫ q, F q ∂(volume.restrict D).prod ((beta p).restrict (Ioo ε 1))) =
      ∫ z in Cylinder.slab ε 1 D, (p : ℝ) * (Cylinder.axial k z) ^ (p - 1) * F (profileCoordinates k z) := by
  rw [beta_restrict_density hp hε,
    prod_withDensity_right (by fun_prop : Measurable (fun s : ℝ => ENNReal.ofReal ((p : ℝ) * s ^ (p - 1)))),
    integral_withDensity_eq_integral_toReal_smul
      (by fun_prop : Measurable (fun q : Space k × ℝ => ENNReal.ofReal ((p : ℝ) * q.2 ^ (p - 1))))
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have he : (fun q : Space k × ℝ => (ENNReal.ofReal ((p : ℝ) * q.2 ^ (p - 1))).toReal • F q) =ᵐ[
      (volume.restrict D).prod (volume.restrict (Ioo ε 1))] (fun q => (p : ℝ) * q.2 ^ (p - 1) * F q) := by
    filter_upwards [(Measure.quasiMeasurePreserving_snd
      (μ := volume.restrict D) (ν := volume.restrict (Ioo ε 1))).ae (ae_restrict_mem measurableSet_Ioo)] with q hq
    rw [ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (hε.trans hq.1.le) _)), smul_eq_mul]
  rw [integral_congr_ae he]
  exact ((profileCoordinates_slab_preserving ε D).integral_comp
    (profileCoordinates k).toHomeomorph.measurableEmbedding (fun q => (p : ℝ) * q.2 ^ (p - 1) * F q)).symm

theorem profile_slab_integral_tendsto {α : Type*} [MeasurableSpace α] (μ : Measure α) [SFinite μ]
    {p : ℕ} [NeZero p] (hp : 0 < p) {F : α × ℝ → ℝ} (hF : Integrable F (μ.prod (beta p))) :
    Tendsto (fun j => ∫ q, F q ∂μ.prod ((beta p).restrict (Ioo (RealLine.endpointSequence 1 j) 1))) atTop
      (𝓝 (∫ q, F q ∂μ.prod (beta p))) := by
  have hi := tendsto_integral_of_dominated_convergence (μ := μ.prod (beta p))
    (F := fun j q => (Prod.snd ⁻¹' Ioo (RealLine.endpointSequence 1 j) 1).indicator F q) (f := F)
    (fun q => ‖F q‖)
    (fun _ => hF.aestronglyMeasurable.indicator (measurable_snd measurableSet_Ioo)) hF.norm
    (fun j => by
      filter_upwards [] with q
      by_cases hq : q ∈ Prod.snd ⁻¹' Ioo (RealLine.endpointSequence 1 j) 1
      · simp only [indicator_of_mem hq, le_refl]
      · simp only [indicator_of_notMem hq, norm_zero, norm_nonneg])
    (by
      filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := μ) (ν := beta p)).ae (beta_ae_mem hp)] with q hq
      apply tendsto_const_nhds.congr'
      filter_upwards [(RealLine.endpointSequence_tendsto 1).eventually (gt_mem_nhds hq.1)] with j hj
      exact (indicator_of_mem (show q ∈ Prod.snd ⁻¹' Ioo (RealLine.endpointSequence 1 j) 1 from ⟨hj, hq.2⟩) F).symm)
  have he (j : ℕ) : (∫ q, (Prod.snd ⁻¹' Ioo (RealLine.endpointSequence 1 j) 1).indicator F q ∂μ.prod (beta p)) =
      ∫ q, F q ∂μ.prod ((beta p).restrict (Ioo (RealLine.endpointSequence 1 j) 1)) := by
    rw [integral_indicator (measurable_snd measurableSet_Ioo)]
    rw [show Prod.snd ⁻¹' Ioo (RealLine.endpointSequence 1 j) 1 =
      univ ×ˢ Ioo (RealLine.endpointSequence 1 j) 1 by ext q; simp]
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  simpa only [he] using hi

end HotSpots.Barrel
