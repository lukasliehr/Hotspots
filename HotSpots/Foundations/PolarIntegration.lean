import HotSpots.Foundations.PolarCoordinates

/-! Normalized polar integration, with the exact radius power d-1. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Metric Function
open scoped ENNReal

namespace HotSpots.Polar

theorem radialBase_lintegral (d : ℕ) {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ r : PositiveRadius, F r.1 ∂radialBase d) =
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (d - 1)) * F r := by
  unfold radialBase Measure.volumeIoiPow
  have hw : Measurable (fun r : PositiveRadius => ENNReal.ofReal (r.1 ^ (d - 1))) :=
    (measurable_subtype_coe.pow_const _).ennreal_ofReal
  have hFR : Measurable (fun r : PositiveRadius => F r.1) := hF.comp measurable_subtype_coe
  rw [lintegral_withDensity_eq_lintegral_mul _ hw hFR]
  exact lintegral_subtype_comap measurableSet_Ioi (fun r => ENNReal.ofReal (r ^ (d - 1)) * F r)

theorem radialBase_integral (d : ℕ) (F : ℝ → ℝ) :
    (∫ r : PositiveRadius, F r.1 ∂radialBase d) = ∫ r in Ioi (0 : ℝ), r ^ (d - 1) * F r := by
  unfold radialBase Measure.volumeIoiPow
  rw [integral_withDensity_eq_integral_toReal_smul
    (measurable_subtype_coe.pow_const _).ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have he : (fun r : PositiveRadius => (ENNReal.ofReal (r.1 ^ (d - 1))).toReal • F r.1) =
      fun r => r.1 ^ (d - 1) * F r.1 := by
    funext r
    rw [ENNReal.toReal_ofReal (pow_nonneg r.2.out.le _), smul_eq_mul]
  rw [he]
  exact integral_subtype_comap measurableSet_Ioi (fun r => r ^ (d - 1) * F r)

theorem polar_lintegral {d : ℕ} (hd : 0 < d) {H : Space d → ℝ≥0∞} (hH : Measurable H) :
    (∫⁻ x, H x) = surfaceMass d * ∫⁻ r in Ioi (0 : ℝ),
      ENNReal.ofReal (r ^ (d - 1)) * ∫⁻ ω : UnitSphere d, H (r • (ω : Space d)) ∂sphereProbability d := by
  have hinner : Measurable (fun r : ℝ => ∫⁻ ω : UnitSphere d,
      H (r • (ω : Space d)) ∂sphereProbability d) := by
    apply Measurable.lintegral_prod_right
    exact hH.comp (measurable_fst.smul (measurable_subtype_coe.comp measurable_snd))
  calc
    _ = ∫⁻ z, H (assembly d z) ∂(volume : Measure (Space d)).toSphere.prod (radialBase d) :=
      ((assembly_measurePreserving hd).lintegral_comp hH).symm
    _ = surfaceMass d * ∫⁻ z, H (assembly d z) ∂(sphereProbability d).prod (radialBase d) := by
      rw [rawProduct_eq hd, lintegral_smul_measure]
      rfl
    _ = surfaceMass d * ∫⁻ r : PositiveRadius, ∫⁻ ω : UnitSphere d,
        H (r.1 • (ω : Space d)) ∂sphereProbability d ∂radialBase d := by
      congr 1
      exact lintegral_prod_symm _ (hH.comp (assembly_measurableEmbedding d).measurable).aemeasurable
    _ = _ := by rw [radialBase_lintegral d hinner]

theorem polar_integral {d : ℕ} (hd : 0 < d) {H : Space d → ℝ} (hH : Integrable H volume) :
    (∫ x, H x) = surfaceMassReal d * ∫ r in Ioi (0 : ℝ),
      r ^ (d - 1) * ∫ ω : UnitSphere d, H (r • (ω : Space d)) ∂sphereProbability d := by
  have hiRaw : Integrable (H ∘ assembly d)
      ((volume : Measure (Space d)).toSphere.prod (radialBase d)) :=
    (assembly_measurePreserving hd).integrable_comp_of_integrable hH
  have hi : Integrable (H ∘ assembly d) ((sphereProbability d).prod (radialBase d)) := by
    apply (integrable_smul_measure (surfaceMass_ne_zero hd) (surfaceMass_ne_top d)).mp
    rw [← rawProduct_eq hd]
    exact hiRaw
  calc
    _ = ∫ z, H (assembly d z) ∂(volume : Measure (Space d)).toSphere.prod (radialBase d) :=
      ((assembly_measurePreserving hd).integral_comp (assembly_measurableEmbedding d) H).symm
    _ = surfaceMassReal d * ∫ z, H (assembly d z) ∂(sphereProbability d).prod (radialBase d) := by
      rw [rawProduct_eq hd, integral_smul_measure, surfaceMass_eq,
        ENNReal.toReal_ofReal (surfaceMassReal_pos hd).le, smul_eq_mul]
    _ = surfaceMassReal d * ∫ r : PositiveRadius, ∫ ω : UnitSphere d,
        H (r.1 • (ω : Space d)) ∂sphereProbability d ∂radialBase d := by
      congr 1
      exact integral_prod_symm _ hi
    _ = _ := by
      congr 1
      exact radialBase_integral d (fun r => ∫ ω : UnitSphere d,
        H (r • (ω : Space d)) ∂sphereProbability d)

end HotSpots.Polar
