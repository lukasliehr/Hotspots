import HotSpots.Foundations.PolarCoordinates

/-! The explicit real-radius density corresponding to a radial ambient density. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Metric Function
open scoped ENNReal

namespace HotSpots.Polar

theorem radialRealMeasure_density (d : ℕ) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    radialRealMeasure d g = surfaceMass d •
      (volume.restrict (Ioi (0 : ℝ))).withDensity (fun r => ENNReal.ofReal (r ^ (d - 1)) * g r) := by
  have hsub : MeasurePreserving (Subtype.val : PositiveRadius → ℝ)
      (volume.comap Subtype.val) (volume.restrict (Ioi (0 : ℝ))) :=
    ⟨measurable_subtype_coe, map_comap_subtype_coe measurableSet_Ioi volume⟩
  have hw : Measurable (fun r : ℝ => ENNReal.ofReal (r ^ (d - 1)) * g r) :=
    (measurable_id.pow_const _).ennreal_ofReal.mul hg
  have ht := MeasureTransport.withDensity_map hsub hw
  have he : (volume.comap (Subtype.val : PositiveRadius → ℝ)).withDensity
      (fun r => ENNReal.ofReal (r.1 ^ (d - 1)) * g r.1) =
        (radialBase d).withDensity (fun r => g r.1) := by
    unfold radialBase Measure.volumeIoiPow
    have hpow : Measurable (fun r : PositiveRadius => ENNReal.ofReal (r.1 ^ (d - 1))) :=
      (measurable_subtype_coe.pow_const _).ennreal_ofReal
    have hgr : Measurable (fun r : PositiveRadius => g r.1) := hg.comp measurable_subtype_coe
    exact withDensity_mul _ hpow hgr
  rw [he] at ht
  rw [radialRealMeasure, radialMeasure, Measure.map_smul, ht.map_eq]

theorem radialRealMeasure_integral {d : ℕ} (hd : 0 < d) {g : ℝ → ℝ}
    (hg : Measurable g) (hn : ∀ r, 0 ≤ g r) (F : ℝ → ℝ) :
    (∫ r, F r ∂radialRealMeasure d (fun r => ENNReal.ofReal (g r))) =
      surfaceMassReal d * ∫ r in Ioi (0 : ℝ), r ^ (d - 1) * g r * F r := by
  rw [radialRealMeasure_density d hg.ennreal_ofReal, integral_smul_measure,
    surfaceMass_eq, ENNReal.toReal_ofReal (surfaceMassReal_pos hd).le, smul_eq_mul]
  congr 1
  have hm : Measurable (fun r : ℝ => ENNReal.ofReal (r ^ (d - 1)) * ENNReal.ofReal (g r)) :=
    (measurable_id.pow_const _).ennreal_ofReal.mul hg.ennreal_ofReal
  rw [integral_withDensity_eq_integral_toReal_smul hm
    (Filter.Eventually.of_forall fun _ => ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r hr
  change (ENNReal.ofReal (r ^ (d - 1)) * ENNReal.ofReal (g r)).toReal • F r = _
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr.le _),
    ENNReal.toReal_ofReal (hn r), smul_eq_mul]

end HotSpots.Polar
