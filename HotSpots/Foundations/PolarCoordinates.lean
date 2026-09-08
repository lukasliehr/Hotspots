import HotSpots.Foundations.PolarAssembly

/-! Total polar coordinates, with an arbitrary direction assigned at the origin. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Metric Function
open scoped ENNReal

namespace HotSpots.Polar

def direction {d : ℕ} (ω₀ : UnitSphere d) (x : Space d) : UnitSphere d :=
  ⟨if x = 0 then (ω₀ : Space d) else ‖x‖⁻¹ • x, by
    split_ifs with hx
    · exact ω₀.2
    · simp only [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
        abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]⟩

@[simp] theorem direction_zero {d : ℕ} (ω₀ : UnitSphere d) :
    direction ω₀ (0 : Space d) = ω₀ := by
  apply Subtype.ext
  simp [direction]

theorem direction_coe_of_ne_zero {d : ℕ} (ω₀ : UnitSphere d) {x : Space d} (hx : x ≠ 0) :
    (direction ω₀ x : Space d) = ‖x‖⁻¹ • x := by
  simp [direction, hx]

theorem direction_measurable {d : ℕ} (ω₀ : UnitSphere d) : Measurable (direction ω₀) := by
  unfold direction
  apply Measurable.subtype_mk
  exact Measurable.ite (measurableSet_singleton (0 : Space d)) measurable_const
    (continuous_norm.measurable.inv.smul measurable_id)

theorem direction_assembly {d : ℕ} (ω₀ : UnitSphere d) (z : UnitSphere d × PositiveRadius) :
    direction ω₀ (assembly d z) = z.1 := by
  apply Subtype.ext
  change (if assembly d z = 0 then (ω₀ : Space d) else ‖assembly d z‖⁻¹ • assembly d z) = _
  rw [if_neg (assembly_ne_zero d z), assembly_norm, assembly, smul_smul,
    inv_mul_cancel₀ z.2.2.out.ne', one_smul]

def coordinates {d : ℕ} (ω₀ : UnitSphere d) (x : Space d) : UnitSphere d × ℝ :=
  (direction ω₀ x, ‖x‖)

theorem coordinates_measurable {d : ℕ} (ω₀ : UnitSphere d) : Measurable (coordinates ω₀) :=
  (direction_measurable ω₀).prodMk continuous_norm.measurable

theorem coordinates_assembly {d : ℕ} (ω₀ : UnitSphere d) :
    coordinates ω₀ ∘ assembly d = Prod.map id (Subtype.val : PositiveRadius → ℝ) := by
  funext z
  apply Prod.ext
  · exact direction_assembly ω₀ z
  · exact assembly_norm d z

def radialRealMeasure (d : ℕ) (g : ℝ → ℝ≥0∞) : Measure ℝ :=
  (radialMeasure d g).map (Subtype.val : PositiveRadius → ℝ)

theorem radial_coordinates_map {d : ℕ} (hd : 0 < d) (ω₀ : UnitSphere d)
    {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    (volume.withDensity (fun x : Space d => g ‖x‖)).map (coordinates ω₀) =
      (sphereProbability d).prod (radialRealMeasure d g) := by
  rw [← normalized_radial_assembly_map hd hg,
    Measure.map_map (coordinates_measurable ω₀) (assembly_measurableEmbedding d).measurable,
    coordinates_assembly]
  rw [← Measure.map_prod_map (sphereProbability d) (radialMeasure d g)
    measurable_id measurable_subtype_coe, Measure.map_id]
  rfl

theorem radialMeasure_isProbability {d : ℕ} (hd : 0 < d) {g : ℝ → ℝ≥0∞}
    (hg : Measurable g) [IsProbabilityMeasure (volume.withDensity (fun x : Space d => g ‖x‖))] :
    IsProbabilityMeasure (radialMeasure d g) := by
  let : IsProbabilityMeasure (sphereProbability d) := sphereProbability_isProbability hd
  have hh := congrArg (fun μ : Measure (Space d) => μ univ) (normalized_radial_assembly_map hd hg)
  rw [Measure.map_apply (assembly_measurableEmbedding d).measurable MeasurableSet.univ,
    preimage_univ, ← univ_prod_univ, Measure.prod_prod,
    measure_univ (μ := sphereProbability d), one_mul,
    measure_univ (μ := volume.withDensity (fun x : Space d => g ‖x‖))] at hh
  exact ⟨hh⟩

theorem radialRealMeasure_isProbability {d : ℕ} (hd : 0 < d) {g : ℝ → ℝ≥0∞}
    (hg : Measurable g) [IsProbabilityMeasure (volume.withDensity (fun x : Space d => g ‖x‖))] :
    IsProbabilityMeasure (radialRealMeasure d g) := by
  let : IsProbabilityMeasure (radialMeasure d g) := radialMeasure_isProbability hd hg
  exact Measure.isProbabilityMeasure_map measurable_subtype_coe.aemeasurable

end HotSpots.Polar
