import HotSpots.Wings.SpectralLimit.WingOrientedFamily
import HotSpots.Wings.SpectralLimit.WingZeroExtensionLimit

/-! All simplicity, orientation, uniqueness, and L2 convergence conclusions for the actual wing family. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter Metric
open scoped NNReal Topology

namespace HotSpots.Wing
open Cylinder WeightedSobolev

variable {n : ℕ} {c m : ℝ} (hc : 0 ≤ c) (hm : 0 < m)
  (hM : ∀ y : Space n, ‖y‖ ≤ 3 * Real.sqrt n → 4 * excessSum c y ≤ m ^ 2)
  (hn : 0 < n) {E : Space (n + 1) → ℝ} {K : ℝ≥0} (hE : LipschitzWith K E)
  (he : ∀ z, E (reflection n z) = E z)
  (V : Weight (CorePotential.core n))

/-- The zero-extension distance is the norm in the actual varying probability L2 space. -/
structure OrientedLimit (u : graph V) (F : ∀ ell : ℝ, graph (weight hc hm hM hn hE ell)) : Prop where
  eigenvalues_bounded : ∃ L : ℝ, 0 ≤ L ∧
    ∀ᶠ ell : ℝ in atTop, firstValue hc hm hM hn hE ell ≤ L
  core_unit : ‖scalarMap V u‖ = 1
  eigen : ∀ ell, IsFormEigenfunction (weight hc hm hM hn hE ell) (firstValue hc hm hM hn hE ell) (F ell)
  unit : ∀ ell, (∫ z, scalarMap (weight hc hm hM hn hE ell) (F ell) z ^ 2 ∂probability hc hm hM hn hE ell) = 1
  simple_odd : ∀ᶠ ell : ℝ in atTop,
    Module.finrank ℝ (Variational.formEigenspace (scalarMap (weight hc hm hM hn hE ell)) (firstValue hc hm hM hn hE ell)) = 1 ∧
    ∀ G : graph (weight hc hm hM hn hE ell),
      IsFormEigenfunction (weight hc hm hM hn hE ell) (firstValue hc hm hM hn hE ell) G →
      reflectGraph hc hm hM hn hE he ell G = -G
  signs : ∀ᶠ ell : ℝ in atTop, HasHalfSigns hc hm hM hn hE ell (F ell)
  unique : ∀ᶠ ell : ℝ in atTop, ∀ G : graph (weight hc hm hM hn hE ell),
    IsFormEigenfunction (weight hc hm hM hn hE ell) (firstValue hc hm hM hn hE ell) G →
    (∫ z, scalarMap (weight hc hm hM hn hE ell) G z ^ 2 ∂probability hc hm hM hn hE ell) = 1 →
    (∀ᵐ z ∂volume.restrict (Cylinder.domain (4 + length m) (ball (0 : Space n) (2 * Real.sqrt n))),
      0 < scalarMap (weight hc hm hM hn hE ell) G z) → G = F ell
  core : Tendsto (fun ell => scalarMap V (coreRestriction hc hm hM hn hE V ell (F ell))) atTop (𝓝 (scalarMap V u))
  full : Tendsto (fun ell => zeroExtensionDistance hc hm hM hn hE V ell (F ell) (scalarMap V u)) atTop (𝓝 0)

theorem exists_oriented_limit [IsProbabilityMeasure V.measure] {a : ℝ} (ha : 0 < a)
    (hscale : coreDensity E =ᵐ[volume.restrict (CorePotential.core n)] (fun z => a * (V.density z : ℝ)))
    (hEV : ConvexOn ℝ univ E) (hP : ∀ z ∈ closure (CorePotential.core n), 0 ≤ E z)
    (hsym : (fun z => V.density (reflection n z)) =ᵐ[volume.restrict (CorePotential.core n)] V.density)
    {lam : ℝ} (u : graph V) (hs : SpectralLimit hc hm hM hn hE V lam u) (hnu : ‖scalarMap V u‖ = 1)
    (hodd : weightedGraphReflection V hsym u = -u)
    (hup : ∀ᵐ z ∂volume.restrict (Cylinder.domain 4 (ball (0 : Space n) (2 * Real.sqrt n))), 0 < scalarMap V u z)
    (hum : ∀ᵐ z ∂volume.restrict (slab (-4) 0 (ball (0 : Space n) (2 * Real.sqrt n))), scalarMap V u z < 0) :
    ∃ F : ∀ ell : ℝ, graph (weight hc hm hM hn hE ell), OrientedLimit hc hm hM hn hE he V u F := by
  have hSO := eventually_simple_odd hc hm hM hn hE he V hsym ha hscale hEV hP hs hnu hodd
  obtain ⟨F, hF, hunit, hsign⟩ := oriented_family_exists hc hm hM hn hE he (hSO.mono fun _ h => h.2)
  have hcorr : ∀ᶠ ell : ℝ in atTop,
      0 < inner ℝ (scalarMap V (coreRestriction hc hm hM hn hE V ell (F ell))) (scalarMap V u) :=
    hsign.mono fun ell h => core_pairing_positive hc hm hM hn hE V ell (F ell) u h.1 h.2 hup hum
  have hcore := oriented_core_tendsto hc hm hM hn hE V hs hnu F hF hunit hcorr
  have hbound : ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ ell : ℝ in atTop,
      (∫ z, scalarMap (weight hc hm hM hn hE ell) (F ell) z ^ 2 ∂probability hc hm hM hn hE ell) ≤ B ∧
      (∫ z, ‖gradientMap (weight hc hm hM hn hE ell) (F ell) z‖ ^ 2 ∂probability hc hm hM hn hE ell) ≤ B := by
    refine ⟨max 1 (lam + 1), (by positivity), ?_⟩
    filter_upwards [hs.eigenvalues.eventually (gt_mem_nhds (by linarith : lam < lam + 1))] with ell hell
    rw [hunit ell, first_eigen_probability_energy hc hm hM hn hE ell (hF ell) (hunit ell)]
    exact ⟨le_max_left _ _, hell.le.trans (le_max_right _ _)⟩
  have hvalues : ∃ L : ℝ, 0 ≤ L ∧
      ∀ᶠ ell : ℝ in atTop, firstValue hc hm hM hn hE ell ≤ L := by
    refine ⟨max 1 (lam + 1), (by positivity), ?_⟩
    exact (hs.eigenvalues.eventually (Iio_mem_nhds (by linarith : lam < lam + 1))).mono
      fun _ h => h.le.trans (le_max_right _ _)
  refine ⟨F, ⟨hvalues, hnu, hF, hunit, hSO, hsign, ?_, hcore,
    zeroExtensionDistance_tendsto hc hm hM hn hE V hscale hEV he hP F (scalarMap V u) hcore hbound⟩⟩
  filter_upwards [hSO, hsign] with ell hsimple hsigns
  intro G hG hGunit hGp
  exact oriented_first_unique hc hm hM hn hE ell hsimple.1 (hF ell) hG (hunit ell) hGunit hsigns.1 hGp

end HotSpots.Wing
