import HotSpots.Barrel.RadialSpectrum.BarrelProfileWeight
import HotSpots.Barrel.Angular.BarrelGraphDensity

/-! Normalizing the original barrel weight leaves its base profile
probability unchanged. Both formulas therefore use the prescribed W. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal NNReal

namespace HotSpots.Barrel.BaseWeight

variable {k : ℕ} {D : Set (Space k)} (W : BaseWeight D)

theorem profileBaseMeasure_scale (p : ℕ) (R : Space k → ℝ) (c : ℝ≥0) (hc : 0 < c) :
    profileBaseMeasure p D R (W.scale c hc).ennDensity = (c : ℝ≥0∞) • profileBaseMeasure p D R W.ennDensity := by
  unfold profileBaseMeasure
  rw [← withDensity_smul' (c : ℝ≥0∞) _ ENNReal.coe_ne_top]
  congr 1
  funext x
  simp only [ennDensity, scale, ENNReal.coe_mul, Pi.smul_apply, smul_eq_mul, mul_assoc]

theorem profileBaseProbability_scale (p : ℕ) (R : Space k → ℝ) (c : ℝ≥0) (hc : 0 < c) :
    profileBaseProbability p D R (W.scale c hc).ennDensity = profileBaseProbability p D R W.ennDensity := by
  unfold profileBaseProbability
  rw [W.profileBaseMeasure_scale p R c hc]
  exact MeasureProbability.normalize_smul _ (by exact_mod_cast hc.ne') ENNReal.coe_ne_top

theorem profileBaseProbability_normalized (p : ℕ) (ho : IsOpen D) {R : Space k → ℝ}
    (hR : ContinuousOn R (closure D)) (hb : Bornology.IsBounded D) (hn : (domain p D R).Nonempty) :
    profileBaseProbability p D R (W.normalized p ho hR hb hn).ennDensity = profileBaseProbability p D R W.ennDensity := by
  unfold normalized
  exact W.profileBaseProbability_scale p R _ _

theorem normalized_profile_hypotheses (p : ℕ) (hD : IsBoundedConvexDomain D)
    {R : Space k → ℝ} (hR : ContinuousOn R (closure D)) (hc : ConcaveOn ℝ (closure D) R)
    (hpos : ∀ x ∈ closure D, 0 < R x) {rmin rmax : ℝ} (hrmin : 0 < rmin)
    (hbound : ∀ x ∈ D, rmin ≤ R x ∧ R x ≤ rmax) :
    let V := W.normalized p hD.2.1 hR hD.2.2.1 (domain_nonempty p hD.1 hpos)
    IsProbabilityMeasure (weightedVolume p D R V.ennDensity) ∧
      IsProbabilityMeasure (profileBaseProbability p D R W.ennDensity) ∧
      profileBaseProbability p D R V.ennDensity = profileBaseProbability p D R W.ennDensity ∧
      WeightedSobolev.SmoothGraphDensity (V.onBarrel p hD.2.1 hR) := by
  dsimp only
  exact ⟨W.normalized_isProbability p hD.2.1 hR hD.2.2.1 (domain_nonempty p hD.1 hpos),
    W.profileBaseProbability_isProbability p hD.2.1 hR hrmin hbound hD.2.2.1 hD.1,
    W.profileBaseProbability_normalized p hD.2.1 hR hD.2.2.1 (domain_nonempty p hD.1 hpos),
    barrel_smoothGraphDensity _ hD.2.1 hR hD hc hpos⟩

end HotSpots.Barrel.BaseWeight
