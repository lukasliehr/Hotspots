import HotSpots.Barrel.RadialSpectrum.BarrelProfileWeight
import HotSpots.Barrel.RadialSpectrum.BarrelRadialRestriction
import HotSpots.Barrel.RadialSpectrum.BarrelSmoothProfileWeak
import HotSpots.Sobolev.Cylinder.SlabIntegration
import HotSpots.Barrel.RadialSpectrum.LpEmbeddingRepresentatives

/-! Away from zero radius, the actual product profile measure dominates
ordinary cylinder volume. Restriction is consequently a bounded L2 map. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal NNReal

namespace HotSpots.Barrel

theorem beta_lower_smul {p : ℕ} (hp : 0 < p) {ε : ℝ} (hε : 0 < ε) :
    ENNReal.ofReal ((p : ℝ) * ε ^ (p - 1)) • volume.restrict (Ioo ε 1) ≤ beta p := by
  apply le_trans (b := (beta p).restrict (Ioo ε 1))
  · rw [beta_restrict_density hp hε.le, ← withDensity_const]
    apply withDensity_mono
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    apply ENNReal.ofReal_le_ofReal
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hε.le hs.1.le _) (Nat.cast_nonneg _)
  · exact Measure.restrict_le_self

theorem beta_slab_dominated {p : ℕ} (hp : 0 < p) {ε : ℝ} (hε : 0 < ε) :
    volume.restrict (Ioo ε 1) ≤ (ENNReal.ofReal ((p : ℝ) * ε ^ (p - 1)))⁻¹ • beta p := by
  have hn : ENNReal.ofReal ((p : ℝ) * ε ^ (p - 1)) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (mul_pos (by exact_mod_cast hp) (pow_pos hε _))).ne'
  have h := smul_le_smul_left (ENNReal.ofReal ((p : ℝ) * ε ^ (p - 1)))⁻¹ (beta_lower_smul hp hε)
  simpa only [smul_smul, ENNReal.inv_mul_cancel hn ENNReal.ofReal_ne_top, one_smul] using h

variable {k p : ℕ} [NeZero p] {D : Set (Space k)} (V : WeightedSobolev.Weight D)
  (hp : 0 < p) {ε : ℝ} (hε : 0 < ε)

def profileSlabConstant : ℝ≥0∞ :=
  (V.lower : ℝ≥0∞)⁻¹ * (ENNReal.ofReal ((p : ℝ) * ε ^ (p - 1)))⁻¹

include hp hε in
theorem profileSlabConstant_ne_top : profileSlabConstant V (p := p) (ε := ε) ≠ ∞ := by
  apply ENNReal.mul_ne_top
  · exact ENNReal.inv_ne_top.mpr V.lower_ne_zero
  · exact ENNReal.inv_ne_top.mpr
      (ENNReal.ofReal_pos.mpr (mul_pos (by exact_mod_cast hp) (pow_pos hε _))).ne'

include hp hε in
theorem profileSlab_dominated : (volume.restrict D).prod (volume.restrict (Ioo ε 1)) ≤
    profileSlabConstant V (p := p) (ε := ε) • (V.measure.prod (beta p)) := by
  have h := Measure.prod_mono V.base_le_inverse (beta_slab_dominated hp hε)
  simpa only [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul, profileSlabConstant, mul_comm] using h

theorem profileCoordinates_slab_preserving (ε : ℝ) (D : Set (Space k)) :
    MeasurePreserving (profileCoordinates k) (volume.restrict (Cylinder.slab ε 1 D))
      ((volume.restrict D).prod (volume.restrict (Ioo ε 1))) :=
  (Measure.measurePreserving_swap).comp (Cylinder.coordinate_slab_restrict ε 1 D)

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]

def profileSlabRestriction : Lp E 2 (V.measure.prod (beta p)) →L[ℝ]
    Lp E 2 (volume.restrict (Cylinder.slab ε 1 D)) :=
  (MeasureTransport.pullbackEquiv (profileCoordinates_slab_preserving ε D)
    (profileCoordinates k).toHomeomorph.measurableEmbedding).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (Lp.LpToLpOfMeasureLeSMul (profileSlabConstant_ne_top V hp hε) (profileSlab_dominated V hp hε))

theorem profileSlabRestriction_ae (F : Lp E 2 (V.measure.prod (beta p))) :
    profileSlabRestriction V hp hε E F =ᵐ[volume.restrict (Cylinder.slab ε 1 D)]
      (fun z => F (profileCoordinates k z)) :=
  MeasureTransport.pullbackEquiv_of_representative (profileCoordinates_slab_preserving ε D)
    (profileCoordinates k).toHomeomorph.measurableEmbedding _
    (Lp.coeFn_LpToLpOfMeasureLeSMul (profileSlabConstant_ne_top V hp hε) (profileSlab_dominated V hp hε) F)

include hp hε in
theorem profileSlab_quasiMeasurePreserving : Measure.QuasiMeasurePreserving (profileCoordinates k)
    (volume.restrict (Cylinder.slab ε 1 D)) (V.measure.prod (beta p)) := by
  refine ⟨(profileCoordinates k).continuous.measurable, ?_⟩
  rw [(profileCoordinates_slab_preserving ε D).map_eq]
  exact Measure.absolutelyContinuous_of_le_smul (profileSlab_dominated V hp hε)

theorem profileSlabRestriction_of_representative (F : Lp E 2 (V.measure.prod (beta p)))
    {f : Space k × ℝ → E} (hF : F =ᵐ[V.measure.prod (beta p)] f) :
    profileSlabRestriction V hp hε E F =ᵐ[volume.restrict (Cylinder.slab ε 1 D)]
      (fun z => f (profileCoordinates k z)) :=
  (profileSlabRestriction_ae V hp hε E F).trans ((profileSlab_quasiMeasurePreserving V hp hε).ae_eq hF)

end HotSpots.Barrel
