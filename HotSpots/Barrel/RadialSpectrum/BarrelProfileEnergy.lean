import HotSpots.Barrel.RadialSpectrum.BarrelProfileDerivativeMaps

/-! Exact normalized profile energy, including its integrability, for
the actual bounded derivative maps on radial gradient fields. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace HotSpots.Barrel

def profileEnergyDensity {k : ℕ} (R : Space k → ℝ)
    (A : Space k × ℝ → Space k) (B : Space k × ℝ → ℝ) (q : Space k × ℝ) : ℝ :=
  ‖A q - (q.2 / R q.1 * B q) • gradient R q.1‖ ^ 2 + |B q / R q.1| ^ 2

variable {k p : ℕ} [NeZero p] (hp : 0 < p) {D : Set (Space k)} (ho : IsOpen D)
  {R : Space k → ℝ} (hR : ContinuousOn R (closure D)) (hpos : ∀ x ∈ D, 0 < R x)
  {w : Space k → ℝ≥0∞} (hw : Measurable w) [IsProbabilityMeasure (weightedVolume p D R w)]
  {a C : ℝ≥0} (hLip : LipschitzOnWith a R D) (hbound : ∀ x ∈ D, R x ≤ C)

theorem profileDerivative_energy_components (G : Lp (Space (k + p)) 2 (weightedVolume p D R w)) :
    ∀ᵐ q ∂(profileBaseProbability p D R w).prod (beta p),
      profileAMap hp ho hR hpos hw hLip G q -
        (q.2 / R q.1 * profileBMap hp ho hR hpos hw hbound G q) • gradient R q.1 =
          radialBaseMap hp ho hR hpos hw G q ∧
      profileBMap hp ho hR hpos hw hbound G q / R q.1 = radialComponentMap hp ho hR hpos hw G q := by
  filter_upwards [profileAMap_ae hp ho hR hpos hw hLip G,
    profileBMap_ae hp ho hR hpos hw hbound G,
    profileProbability_ae_region hp ho.measurableSet R w] with q hA hB hq
  have hn : R q.1 ≠ 0 := (hpos _ hq.1).ne'
  have he : q.2 / R q.1 * profileBMap hp ho hR hpos hw hbound G q =
      q.2 * radialComponentMap hp ho hR hpos hw G q := by
    rw [hB]
    field_simp
  constructor
  · rw [he, hA, add_sub_cancel_right]
  · rw [hB, mul_div_cancel_left₀ _ hn]

theorem profileDerivative_energy_ae (G : Lp (Space (k + p)) 2 (weightedVolume p D R w)) :
    profileEnergyDensity R (profileAMap hp ho hR hpos hw hLip G)
      (profileBMap hp ho hR hpos hw hbound G) =ᵐ[(profileBaseProbability p D R w).prod (beta p)]
      (fun q => ‖radialBaseMap hp ho hR hpos hw G q‖ ^ 2 +
        ‖radialComponentMap hp ho hR hpos hw G q‖ ^ 2) := by
  filter_upwards [profileDerivative_energy_components hp ho hR hpos hw hLip hbound G] with q hq
  simp only [profileEnergyDensity, hq.1, hq.2, Real.norm_eq_abs]

theorem profileDerivative_energy_integrable (G : Lp (Space (k + p)) 2 (weightedVolume p D R w)) :
    Integrable (profileEnergyDensity R (profileAMap hp ho hR hpos hw hLip G)
      (profileBMap hp ho hR hpos hw hbound G)) ((profileBaseProbability p D R w).prod (beta p)) :=
  ((Lp.memLp (radialBaseMap hp ho hR hpos hw G)).norm.integrable_sq.add
    (Lp.memLp (radialComponentMap hp ho hR hpos hw G)).norm.integrable_sq).congr
      (profileDerivative_energy_ae hp ho hR hpos hw hLip hbound G).symm

theorem profileDerivative_energy_identity (G : Lp (Space (k + p)) 2 (weightedVolume p D R w)) :
    (∫ q, profileEnergyDensity R (profileAMap hp ho hR hpos hw hLip G)
      (profileBMap hp ho hR hpos hw hbound G) q ∂(profileBaseProbability p D R w).prod (beta p)) =
        ‖angularVectorProjection hp ho hR hw G‖ ^ 2 := by
  rw [integral_congr_ae (profileDerivative_energy_ae hp ho hR hpos hw hLip hbound G),
    integral_add (Lp.memLp (radialBaseMap hp ho hR hpos hw G)).norm.integrable_sq
      (Lp.memLp (radialComponentMap hp ho hR hpos hw G)).norm.integrable_sq,
    ← BoundedWeight.l2_norm_sq_integral, ← BoundedWeight.l2_norm_sq_integral,
    radialGradient_norm_square hp ho hR hpos hw]

theorem profileDerivative_energy_identity_of_fixed (G : Lp (Space (k + p)) 2 (weightedVolume p D R w))
    (hG : angularVectorProjection hp ho hR hw G = G) :
    ‖G‖ ^ 2 = ∫ q, profileEnergyDensity R (profileAMap hp ho hR hpos hw hLip G)
      (profileBMap hp ho hR hpos hw hbound G) q ∂(profileBaseProbability p D R w).prod (beta p) := by
  rw [profileDerivative_energy_identity, hG]

theorem profileDerivative_energy_tendsto {ι : Type*} {l : Filter ι}
    {Gs : ι → Lp (Space (k + p)) 2 (weightedVolume p D R w)}
    {G : Lp (Space (k + p)) 2 (weightedVolume p D R w)} (ht : Tendsto Gs l (𝓝 G)) :
    Tendsto (fun i => ∫ q, profileEnergyDensity R (profileAMap hp ho hR hpos hw hLip (Gs i))
      (profileBMap hp ho hR hpos hw hbound (Gs i)) q ∂(profileBaseProbability p D R w).prod (beta p)) l
      (𝓝 (∫ q, profileEnergyDensity R (profileAMap hp ho hR hpos hw hLip G)
        (profileBMap hp ho hR hpos hw hbound G) q ∂(profileBaseProbability p D R w).prod (beta p))) := by
  simp only [profileDerivative_energy_identity hp ho hR hpos hw hLip hbound]
  exact (((angularVectorProjection hp ho hR hw).continuous.tendsto G).comp ht).norm.pow 2

end HotSpots.Barrel
