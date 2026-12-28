import HotSpots.Wings.SpectralLimit.WingCoreCompactness
import HotSpots.Wings.SpectralLimit.WingEigenProbability
import HotSpots.Wings.SpectralLimit.CoreRayleighEquality

/-! A convergent sequence of actual first eigenvalues controls the energy of an actual unit core limit. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter Metric
open scoped NNReal Topology

namespace HotSpots.Wing
open WeightedSobolev

variable {n : ℕ} {c m : ℝ} (hc : 0 ≤ c) (hm : 0 < m)
  (hM : ∀ y : Space n, ‖y‖ ≤ 3 * Real.sqrt n → 4 * excessSum c y ≤ m ^ 2)
  (hn : 0 < n) {E : Space (n + 1) → ℝ} {K : ℝ≥0} (hE : LipschitzWith K E)
  (V : Weight (CorePotential.core n)) [IsProbabilityMeasure V.measure]
  {a : ℝ} (ha : 0 < a)
  (hscale : coreDensity E =ᵐ[volume.restrict (CorePotential.core n)] (fun z => a * (V.density z : ℝ)))
  (hEV : ConvexOn ℝ univ E) (he : ∀ z, E (Cylinder.reflection n z) = E z)
  (hP : ∀ z ∈ closure (CorePotential.core n), 0 ≤ E z)
  (e : ℕ → ℝ) (heℓ : Tendsto e atTop atTop)

include ha hscale hEV he hP heℓ

theorem eigenvalue_cluster_core (F : ∀ j, graph (weight hc hm hM hn hE (e j)))
    (hF : ∀ j, IsFormEigenfunction (weight hc hm hM hn hE (e j)) (firstValue hc hm hM hn hE (e j)) (F j))
    (hunit : ∀ j, (∫ z, scalarMap (weight hc hm hM hn hE (e j)) (F j) z ^ 2 ∂probability hc hm hM hn hE (e j)) = 1)
    {L : ℝ} (hL : Tendsto (fun j => firstValue hc hm hM hn hE (e j)) atTop (𝓝 L)) :
    ∃ f : graph V, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun j => scalarMap V (coreRestriction hc hm hM hn hE V (e (φ j)) (F (φ j)))) atTop (𝓝 (scalarMap V f)) ∧
      ‖scalarMap V f‖ = 1 ∧ (∫ z, scalarMap V f z ∂V.measure) = 0 ∧
      energy V f f ≤ L ∧ coreFirst V hn ≤ L := by
  have hPo : ∀ z ∈ CorePotential.core n, 0 ≤ E z := fun z hz => hP z (subset_closure hz)
  obtain ⟨M, hMbound⟩ := (Metric.isBounded_range_of_tendsto (fun j => firstValue hc hm hM hn hE (e j)) hL).exists_norm_le
  have hbound : ∃ B : ℝ, 0 ≤ B ∧ ∀ j,
      (∫ z, scalarMap (weight hc hm hM hn hE (e j)) (F j) z ^ 2 ∂probability hc hm hM hn hE (e j)) ≤ B ∧
      (∫ z, ‖gradientMap (weight hc hm hM hn hE (e j)) (F j) z‖ ^ 2 ∂probability hc hm hM hn hE (e j)) ≤ B := by
    refine ⟨max 1 M, (by positivity), fun j => ?_⟩
    rw [hunit j, first_eigen_probability_energy hc hm hM hn hE (e j) (hF j) (hunit j)]
    exact ⟨le_max_left _ _, ((le_abs_self _).trans (hMbound _ (mem_range_self j))).trans (le_max_right _ _)⟩
  obtain ⟨f, φ, hφ, hf, henergy, hle, hnf, hmf⟩ := core_compactness_unit hc hm hM hn hE V ha hscale hEV he hP e heℓ F hbound hunit
    (fun j => first_eigen_probability_mean hc hm hM hn hE (e j) (hF j))
  have hZ := ((normalization_tendsto hc hm hM hn hE he hPo).comp heℓ).div_const a
  rw [core_scale_eq_normalization V hscale, div_self ha.ne'] at hZ
  have hupper := hZ.mul hL
  simp only [one_mul] at hupper
  have hupperφ := hupper.comp hφ.tendsto_atTop
  have hlelim := le_of_tendsto_of_tendsto' henergy hupperφ (fun j => by
    have hh := core_energy_le_probability hc hm hM hn hE V (e (φ j)) ha hscale hPo (F (φ j))
    rw [first_eigen_probability_energy hc hm hM hn hE (e (φ j)) (hF (φ j)) (hunit (φ j))] at hh
    exact hh)
  have hlow := core_first_energy V hn hmf
  rw [hnf, one_pow, mul_one] at hlow
  exact ⟨f, φ, hφ, hf, hnf, hmf, hle.trans hlelim, hlow.trans (hle.trans hlelim)⟩

theorem eigenvalue_cluster_signed (F : ∀ j, graph (weight hc hm hM hn hE (e j)))
    (hF : ∀ j, IsFormEigenfunction (weight hc hm hM hn hE (e j)) (firstValue hc hm hM hn hE (e j)) (F j))
    (hunit : ∀ j, (∫ z, scalarMap (weight hc hm hM hn hE (e j)) (F j) z ^ 2 ∂probability hc hm hM hn hE (e j)) = 1)
    (hL : Tendsto (fun j => firstValue hc hm hM hn hE (e j)) atTop (𝓝 (coreFirst V hn)))
    (u : graph V) (hu : IsFormEigenfunction V (coreFirst V hn) u) (hnu : ‖scalarMap V u‖ = 1)
    (hsimple : Module.finrank ℝ (Variational.formEigenspace (scalarMap V) (coreFirst V hn)) = 1) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      (Tendsto (fun j => scalarMap V (coreRestriction hc hm hM hn hE V (e (φ j)) (F (φ j)))) atTop (𝓝 (scalarMap V u)) ∨
       Tendsto (fun j => scalarMap V (coreRestriction hc hm hM hn hE V (e (φ j)) (F (φ j)))) atTop (𝓝 (-scalarMap V u))) := by
  obtain ⟨f, φ, hφ, hf, hnf, hmf, hle, _⟩ := eigenvalue_cluster_core hc hm hM hn hE V ha hscale hEV he hP e heℓ F hF hunit hL
  have heq : energy V f f = coreFirst V hn * ‖scalarMap V f‖ ^ 2 := by
    rw [hnf, one_pow, mul_one]
    exact le_antisymm hle (by simpa only [hnf, one_pow, mul_one] using core_first_energy V hn hmf)
  have hfe := core_rayleigh_equality V hn (norm_ne_zero_iff.mp (by rw [hnf]; norm_num)) hmf heq
  rcases Variational.unit_eigen_eq_or_neg (scalarMap V) hsimple hu hfe hnu hnf with h | h
  · exact ⟨φ, hφ, Or.inl (by simpa only [h] using hf)⟩
  · exact ⟨φ, hφ, Or.inr (by simpa only [h, map_neg] using hf)⟩

end HotSpots.Wing
