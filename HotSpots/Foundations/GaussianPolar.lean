import HotSpots.Foundations.GaussianRotation
import HotSpots.Foundations.PolarCoordinates

/-! The actual standard Gaussian has independent radius and uniform direction. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Metric Function
open scoped ENNReal

namespace HotSpots.StandardGaussian

theorem probability_eq_withDensity (d : ℕ) :
    probability d = volume.withDensity (fun x => ENNReal.ofReal (density d x)) := by
  have ht := MeasureTransport.withDensity_map (PiLp.volume_preserving_toLp (Fin d))
    (density_contDiff d).continuous.measurable.ennreal_ofReal
  change MeasurePreserving (WithLp.toLp 2 : (Fin d → ℝ) → Space d)
    (volume.withDensity (fun x => ENNReal.ofReal (piDensity d x)))
    (volume.withDensity (fun x => ENNReal.ofReal (density d x))) at ht
  rw [← pi_probability_density] at ht
  rw [← ht.map_eq]
  exact map_pi_eq_stdGaussian.symm

def radialWeight (d : ℕ) (r : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (((Real.sqrt (2 * Real.pi))⁻¹) ^ d * Real.exp (-r ^ 2 / 2))

theorem radialWeight_measurable (d : ℕ) : Measurable (radialWeight d) := by
  unfold radialWeight
  fun_prop

theorem probability_eq_radialDensity (d : ℕ) :
    probability d = volume.withDensity (fun x : Space d => radialWeight d ‖x‖) := by
  rw [probability_eq_withDensity]
  congr 1
  funext x
  rw [density_eq]
  rfl

def radialProbability (d : ℕ) : Measure ℝ := Polar.radialRealMeasure d (radialWeight d)

theorem radialProbability_isProbability {d : ℕ} (hd : 0 < d) :
    IsProbabilityMeasure (radialProbability d) := by
  let : IsProbabilityMeasure (volume.withDensity (fun x : Space d => radialWeight d ‖x‖)) := by
    rw [← probability_eq_radialDensity]
    infer_instance
  exact Polar.radialRealMeasure_isProbability hd (radialWeight_measurable d)

theorem polar_map {d : ℕ} (hd : 0 < d) (ω₀ : Polar.UnitSphere d) :
    (probability d).map (Polar.coordinates ω₀) =
      (Polar.sphereProbability d).prod (radialProbability d) := by
  rw [probability_eq_radialDensity]
  exact Polar.radial_coordinates_map hd ω₀ (radialWeight_measurable d)

theorem direction_map {d : ℕ} (hd : 0 < d) (ω₀ : Polar.UnitSphere d) :
    (probability d).map (Polar.direction ω₀) = Polar.sphereProbability d := by
  let : IsProbabilityMeasure (radialProbability d) := radialProbability_isProbability hd
  change (probability d).map (Prod.fst ∘ Polar.coordinates ω₀) = _
  rw [← Measure.map_map measurable_fst (Polar.coordinates_measurable ω₀), polar_map hd ω₀,
    Measure.map_fst_prod, measure_univ, one_smul]

theorem norm_map {d : ℕ} (hd : 0 < d) (ω₀ : Polar.UnitSphere d) :
    (probability d).map (fun x : Space d => ‖x‖) = radialProbability d := by
  let : IsProbabilityMeasure (Polar.sphereProbability d) := Polar.sphereProbability_isProbability hd
  let : IsProbabilityMeasure (radialProbability d) := radialProbability_isProbability hd
  change (probability d).map (Prod.snd ∘ Polar.coordinates ω₀) = _
  rw [← Measure.map_map measurable_snd (Polar.coordinates_measurable ω₀), polar_map hd ω₀,
    Measure.map_snd_prod, measure_univ, one_smul]

theorem direction_norm_independent {d : ℕ} (hd : 0 < d) (ω₀ : Polar.UnitSphere d) :
    IndepFun (Polar.direction ω₀) (fun x : Space d => ‖x‖) (probability d) := by
  apply (indepFun_iff_map_prod_eq_prod_map_map
    (Polar.direction_measurable ω₀).aemeasurable continuous_norm.aemeasurable).mpr
  rw [direction_map hd ω₀, norm_map hd ω₀]
  exact polar_map hd ω₀

theorem radial_second_moment {d : ℕ} (hd : 0 < d) (ω₀ : Polar.UnitSphere d) :
    (∫ r, r ^ 2 ∂radialProbability d) = (d : ℝ) := by
  rw [← norm_map hd ω₀, integral_map continuous_norm.aemeasurable (by fun_prop)]
  exact second_moment d

theorem probability_singleton_zero {d : ℕ} (hd : 0 < d) :
    probability d {0} = 0 := by
  let : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  rw [probability_eq_withDensity]
  exact withDensity_absolutelyContinuous volume _ (measure_singleton (0 : Space d))

section RandomVariable

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {d : ℕ} (hd : 0 < d) (ω₀ : Polar.UnitSphere d) {X : Ω → Space d}
    (hXm : AEMeasurable X μ) (hX : μ.map X = probability d)

include hd ω₀ hXm hX

theorem polar_map_of_map :
    μ.map (fun ω => Polar.coordinates ω₀ (X ω)) =
      (Polar.sphereProbability d).prod (radialProbability d) := by
  change μ.map (Polar.coordinates ω₀ ∘ X) = _
  rw [← AEMeasurable.map_map_of_aemeasurable
    (Polar.coordinates_measurable ω₀).aemeasurable hXm, hX, polar_map hd ω₀]

theorem direction_map_of_map :
    μ.map (fun ω => Polar.direction ω₀ (X ω)) = Polar.sphereProbability d := by
  change μ.map (Polar.direction ω₀ ∘ X) = _
  rw [← AEMeasurable.map_map_of_aemeasurable
    (Polar.direction_measurable ω₀).aemeasurable hXm, hX, direction_map hd ω₀]

theorem norm_map_of_map :
    μ.map (fun ω => ‖X ω‖) = radialProbability d := by
  change μ.map ((fun x : Space d => ‖x‖) ∘ X) = _
  rw [← AEMeasurable.map_map_of_aemeasurable continuous_norm.aemeasurable hXm,
    hX, norm_map hd ω₀]

theorem direction_norm_independent_of_map [IsFiniteMeasure μ] :
    IndepFun (fun ω => Polar.direction ω₀ (X ω)) (fun ω => ‖X ω‖) μ := by
  apply (indepFun_iff_map_prod_eq_prod_map_map
    ((Polar.direction_measurable ω₀).comp_aemeasurable hXm)
    (continuous_norm.measurable.comp_aemeasurable hXm)).mpr
  change μ.map (fun ω => Polar.coordinates ω₀ (X ω)) =
    (μ.map (fun ω => Polar.direction ω₀ (X ω))).prod (μ.map (fun ω => ‖X ω‖))
  rw [direction_map_of_map hd ω₀ hXm hX, norm_map_of_map hd ω₀ hXm hX]
  exact polar_map_of_map hd ω₀ hXm hX

end RandomVariable

end HotSpots.StandardGaussian
