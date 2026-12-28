import HotSpots.Wings.SpectralLimit.WingSpectralLimit
import HotSpots.Wings.Confinement.WingActualOddRayleigh

/-! The complete L2 spectral limit for the constructed shifted core extension, in the required parameter order. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter Metric
open scoped NNReal Topology ContDiff

namespace HotSpots.Wing
open Cylinder WeightedSobolev

variable {n : ℕ} {c m : ℝ} (hc : 0 ≤ c) (hm : 0 < m)
  (hM : ∀ y : Space n, ‖y‖ ≤ 3 * Real.sqrt n → 4 * excessSum c y ≤ m ^ 2)
  (hn : 0 < n) {E : Space (n + 1) → ℝ} {K : ℝ≥0} (hE : LipschitzWith K E)
  (V : Weight (CorePotential.core n))

/-- The actual eigenvalue limit and both possible signed limits for any probability-unit first eigenfamily. -/
structure SpectralLimit (lam : ℝ) (u : graph V) : Prop where
  eigenvalues : Tendsto (firstValue hc hm hM hn hE) atTop (𝓝 lam)
  signed (e : ℕ → ℝ) (heℓ : Tendsto e atTop atTop)
    (F : ∀ j, graph (weight hc hm hM hn hE (e j)))
    (hF : ∀ j, IsFormEigenfunction (weight hc hm hM hn hE (e j)) (firstValue hc hm hM hn hE (e j)) (F j))
    (hunit : ∀ j, (∫ z, scalarMap (weight hc hm hM hn hE (e j)) (F j) z ^ 2 ∂probability hc hm hM hn hE (e j)) = 1) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      (Tendsto (fun j => scalarMap V (coreRestriction hc hm hM hn hE V (e (φ j)) (F (φ j)))) atTop (𝓝 (scalarMap V u)) ∨
       Tendsto (fun j => scalarMap V (coreRestriction hc hm hM hn hE V (e (φ j)) (F (φ j)))) atTop (𝓝 (-scalarMap V u)))

omit V in
theorem shifted_wing_spectral_limit {D b : ℝ} (hD : 0 < D)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ) (hb : 2 ≤ b) (β : ℝ) {s : ℝ}
    (hEV : ConvexOn ℝ univ E) (he : ∀ z, E (reflection n z) = E z)
    (hshift : ∀ z ∈ closure (CorePotential.core n),
      E z = CorePotential.potential ψ β GaussianStatistics.baselineExcess b D z + s)
    (hP : ∀ z ∈ closure (CorePotential.core n), 0 ≤ E z)
    (hfirst : CoreParity.firstValue hD hψ hb β hn = CoreMixed.coreValue hD.le hψ hb β n)
    (hdim : Module.finrank ℝ (Variational.formEigenspace (scalarMap (CoreParity.probability hD hψ hb β hn))
      (CoreMixed.coreValue hD.le hψ hb β n)) = 1)
    (u : graph (CoreParity.probability hD hψ hb β hn))
    (hnu : ‖scalarMap (CoreParity.probability hD hψ hb β hn) u‖ = 1)
    (hu : IsFormEigenfunction (CoreParity.probability hD hψ hb β hn) (CoreMixed.coreValue hD.le hψ hb β n) u)
    (hodd : weightedGraphReflection (CoreParity.probability hD hψ hb β hn) (CoreParity.probability_symmetry hD hψ hb β hn) u = -u) :
    SpectralLimit hc hm hM hn hE (CoreParity.probability hD hψ hb β hn) (CoreMixed.coreValue hD.le hψ hb β n) u := by
  let V := CoreParity.probability hD hψ hb β hn
  have hfirst' : coreFirst V hn = CoreMixed.coreValue hD.le hψ hb β n := hfirst
  obtain ⟨a, ha, hscale⟩ := CoreParity.shifted_core_density_scale hn hD hψ hb β hshift
  have hupper : ∀ ε : ℝ, 0 < ε → ∀ᶠ ell : ℝ in atTop, firstValue hc hm hM hn hE ell < coreFirst V hn + ε := by
    intro ε hε
    rw [hfirst']
    exact firstValue_eventually_lt_core hc hm hM hn hE he (fun z hz => hP z (subset_closure hz)) V
      (CoreParity.probability_symmetry hD hψ hb β hn) ha hscale u hu hodd hε
  refine ⟨?_, ?_⟩
  · simpa only [hfirst'] using firstValue_tendsto_core hc hm hM hn hE V ha hscale hEV he hP hupper
  · exact signed_core_limit hc hm hM hn hE V ha hscale hEV he hP hupper u (hfirst' ▸ hu) hnu (hfirst' ▸ hdim)

end HotSpots.Wing

namespace HotSpots.Wing
open Cylinder WeightedSobolev

theorem actual_wing_spectral_l2 {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hcompact : HasCompactSupport ψ) {β : ℝ} (hβ : 0 < β)
    (hneg : (∫ r, ψ r ∂ProbabilityTheory.gaussianReal 0 (1 / 2)) ≤ -β)
    {b D : ℝ} (hb : 2 ≤ b)
    (hstrong : (CoreParameter.K₁ ψ β GaussianStatistics.baselineExcess b) ^ 2 / 2 < D) :
    let hD := CoreParity.diffusion_pos hstrong
    ∀ᶠ n in atTop, ∀ hn : 0 < n, ∀ {c m : ℝ}, ∀ hc : 0 < c, ∀ hm : 0 < m,
      ∀ hM : (∀ y : Space n, ‖y‖ ≤ 3 * Real.sqrt n → 4 * excessSum c y ≤ m ^ 2),
      ∃ K : ℝ≥0, ∃ E : Space (n + 1) → ℝ, ∃ s : ℝ, ∃ hE : LipschitzWith K E,
        ConvexOn ℝ univ E ∧ (∀ z, E (reflection n z) = E z) ∧
        (∀ z ∈ closure (CorePotential.core n), E z = CorePotential.potential ψ β GaussianStatistics.baselineExcess b D z + s) ∧
        (∀ z ∈ neighborhood n m, 1 ≤ E z) ∧
        ∃ u : graph (CoreParity.probability hD (hψ.of_le (by simp)) hb β hn),
          ‖scalarMap (CoreParity.probability hD (hψ.of_le (by simp)) hb β hn) u‖ = 1 ∧
          IsFormEigenfunction (CoreParity.probability hD (hψ.of_le (by simp)) hb β hn)
            (CoreMixed.coreValue hD.le (hψ.of_le (by simp)) hb β n) u ∧
          weightedGraphReflection (CoreParity.probability hD (hψ.of_le (by simp)) hb β hn)
            (CoreParity.probability_symmetry hD (hψ.of_le (by simp)) hb β hn) u = -u ∧
          (∀ᵐ z ∂volume.restrict (Cylinder.domain 4 (ball (0 : Space n) (2 * Real.sqrt n))),
            0 < scalarMap (CoreParity.probability hD (hψ.of_le (by simp)) hb β hn) u z) ∧
          (∀ᵐ z ∂volume.restrict (slab (-4) 0 (ball (0 : Space n) (2 * Real.sqrt n))),
            scalarMap (CoreParity.probability hD (hψ.of_le (by simp)) hb β hn) u z < 0) ∧
          SpectralLimit hc.le hm hM hn hE (CoreParity.probability hD (hψ.of_le (by simp)) hb β hn)
            (CoreMixed.coreValue hD.le (hψ.of_le (by simp)) hb β n) u := by
  let hD := CoreParity.diffusion_pos hstrong
  have hN : ∀ᶠ n : ℕ in atTop, 5 * CoreParameter.K₂ ψ β GaussianStatistics.baselineExcess b ≤ (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [(CoreParity.core_spectral_discharge hD hψ hcompact hb β hβ hneg hstrong).2, hN] with n hcore hnN
  intro hn c m hc hm hM
  obtain ⟨hfirst, hdim, _, _, _, _, _, u, hnu, hu, hodd, hpos, hnegative⟩ := hcore hn
  obtain ⟨K, E, s, hE, hV, hR, hA, hP⟩ := shifted_core_extension hψ hcompact β
    GaussianStatistics.baselineExcess hb hn hstrong hnN m
  refine ⟨K, E, s, hE, hV, hR, hA, hP, u, hnu, hu, hodd, hpos, hnegative, ?_⟩
  exact shifted_wing_spectral_limit hc.le hm hM hn hE hD (hψ.of_le (by simp)) hb β hV hR hA
    (fun z hz => (by norm_num : (0 : ℝ) ≤ 1).trans (hP z (core_subset_wing_neighborhood hn hm hz)))
    hfirst hdim u hnu hu hodd

end HotSpots.Wing
