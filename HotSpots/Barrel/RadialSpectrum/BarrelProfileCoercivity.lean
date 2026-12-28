import HotSpots.Barrel.RadialSpectrum.BarrelProfileEnergy
import HotSpots.Barrel.RadialSpectrum.BarrelProfileBounds
import HotSpots.Barrel.RadialSpectrum.BarrelEnergy

/-! The elementary energy decoupling applies to the actual profile
derivatives, with the exact loss 1-Lip(R). -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal NNReal

namespace HotSpots.Barrel

variable {k p : ℕ} [NeZero p] (hp : 0 < p) {D : Set (Space k)} (ho : IsOpen D)
  {R : Space k → ℝ} (hR : ContinuousOn R (closure D)) (hpos : ∀ x ∈ D, 0 < R x)
  {w : Space k → ℝ≥0∞} (hw : Measurable w) [IsProbabilityMeasure (weightedVolume p D R w)]
  {a C : ℝ≥0} (hLip : LipschitzOnWith a R D) (hbound : ∀ x ∈ D, R x ≤ C)

theorem profile_energy_coercive (G : Lp (Space (k + p)) 2 (weightedVolume p D R w)) :
    (1 - (a : ℝ)) * (‖profileAMap hp ho hR hpos hw hLip G‖ ^ 2 +
      ‖radialComponentMap hp ho hR hpos hw G‖ ^ 2) ≤ ‖angularVectorProjection hp ho hR hw G‖ ^ 2 := by
  rw [radialGradient_norm_square hp ho hR hpos hw]
  simp only [BoundedWeight.l2_norm_sq_integral]
  rw [← integral_add (Lp.memLp (profileAMap hp ho hR hpos hw hLip G)).norm.integrable_sq
      (Lp.memLp (radialComponentMap hp ho hR hpos hw G)).norm.integrable_sq,
    ← integral_const_mul,
    ← integral_add (Lp.memLp (radialBaseMap hp ho hR hpos hw G)).norm.integrable_sq
      (Lp.memLp (radialComponentMap hp ho hR hpos hw G)).norm.integrable_sq]
  apply integral_mono_ae
    (((Lp.memLp (profileAMap hp ho hR hpos hw hLip G)).norm.integrable_sq.add
      (Lp.memLp (radialComponentMap hp ho hR hpos hw G)).norm.integrable_sq).const_mul _)
    ((Lp.memLp (radialBaseMap hp ho hR hpos hw G)).norm.integrable_sq.add
      (Lp.memLp (radialComponentMap hp ho hR hpos hw G)).norm.integrable_sq)
  filter_upwards [profileSlope_bound hp ho hLip, profileAMap_ae hp ho hR hpos hw hLip G] with q hq hA
  have he : profileAMap hp ho hR hpos hw hLip G q -
      radialComponentMap hp ho hR hpos hw G q • profileSlope R q = radialBaseMap hp ho hR hpos hw G q := by
    rw [hA, profileSlope, smul_smul, mul_comm (radialComponentMap hp ho hR hpos hw G q), add_sub_cancel_right]
  have h := energy_decoupling (profileAMap hp ho hR hpos hw hLip G q) (profileSlope R q)
    (radialComponentMap hp ho hR hpos hw G q) a.coe_nonneg hq
  simpa only [Pi.add_apply, he, Real.norm_eq_abs, sq_abs] using h

theorem profileAMap_sq_le_energy (ha : (a : ℝ) < 1)
    (G : Lp (Space (k + p)) 2 (weightedVolume p D R w)) :
    ‖profileAMap hp ho hR hpos hw hLip G‖ ^ 2 ≤ ‖angularVectorProjection hp ho hR hw G‖ ^ 2 / (1 - (a : ℝ)) := by
  apply (le_div_iff₀ (sub_pos.mpr ha)).mpr
  have h := profile_energy_coercive hp ho hR hpos hw hLip G
  nlinarith [mul_nonneg (sub_pos.mpr ha).le (sq_nonneg ‖radialComponentMap hp ho hR hpos hw G‖)]

include hLip in
theorem radialComponent_sq_le_energy (ha : (a : ℝ) < 1)
    (G : Lp (Space (k + p)) 2 (weightedVolume p D R w)) :
    ‖radialComponentMap hp ho hR hpos hw G‖ ^ 2 ≤ ‖angularVectorProjection hp ho hR hw G‖ ^ 2 / (1 - (a : ℝ)) := by
  apply (le_div_iff₀ (sub_pos.mpr ha)).mpr
  have h := profile_energy_coercive hp ho hR hpos hw hLip G
  nlinarith [mul_nonneg (sub_pos.mpr ha).le (sq_nonneg ‖profileAMap hp ho hR hpos hw hLip G‖)]

include hLip in
theorem profileBMap_sq_le_energy (ha : (a : ℝ) < 1)
    (G : Lp (Space (k + p)) 2 (weightedVolume p D R w)) :
    ‖profileBMap hp ho hR hpos hw hbound G‖ ^ 2 ≤
      (C : ℝ) ^ 2 * ‖angularVectorProjection hp ho hR hw G‖ ^ 2 / (1 - (a : ℝ)) := by
  have h := mul_le_mul_of_nonneg_left (radialComponent_sq_le_energy hp ho hR hpos hw hLip ha G) (sq_nonneg (C : ℝ))
  exact (profileBMap_norm_sq_le hp ho hR hpos hw hbound G).trans (by simpa only [mul_div_assoc] using h)

end HotSpots.Barrel
