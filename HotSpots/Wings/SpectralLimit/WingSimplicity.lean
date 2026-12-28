import HotSpots.Wings.SpectralLimit.WingActualSpectralLimit
import HotSpots.Wings.SpectralLimit.FormOrthogonalEigenpair

/-! Eventual simplicity of the actual first wing eigenspace from common core compactness. -/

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
  (V : Weight (CorePotential.core n))

theorem probability_orthonormal_first_exists (ell : ℝ)
    (hdim : Module.finrank ℝ (Variational.formEigenspace (scalarMap (weight hc hm hM hn hE ell))
      (firstValue hc hm hM hn hE ell)) ≠ 1) :
    ∃ F G : graph (weight hc hm hM hn hE ell),
      IsFormEigenfunction (weight hc hm hM hn hE ell) (firstValue hc hm hM hn hE ell) F ∧
      IsFormEigenfunction (weight hc hm hM hn hE ell) (firstValue hc hm hM hn hE ell) G ∧
      (∫ z, scalarMap (weight hc hm hM hn hE ell) F z ^ 2 ∂probability hc hm hM hn hE ell) = 1 ∧
      (∫ z, scalarMap (weight hc hm hM hn hE ell) G z ^ 2 ∂probability hc hm hM hn hE ell) = 1 ∧
      (∫ z, scalarMap (weight hc hm hM hn hE ell) F z * scalarMap (weight hc hm hM hn hE ell) G z
        ∂probability hc hm hM hn hE ell) = 0 :=
  exists_probability_orthonormal_eigenpair (weight hc hm hM hn hE ell)
    (open_domain_measure_ne_zero (domain_open n m) (domain_nonempty hn hm)) (domain_open n m)
    (Variational.formVector_eigen _ (spectrum hc hm hM hn hE ell) 1) hdim

theorem unit_eigenfamily_bounded (e : ℕ → ℝ)
    (F : ∀ j, graph (weight hc hm hM hn hE (e j)))
    (hF : ∀ j, IsFormEigenfunction (weight hc hm hM hn hE (e j)) (firstValue hc hm hM hn hE (e j)) (F j))
    (hunit : ∀ j, (∫ z, scalarMap (weight hc hm hM hn hE (e j)) (F j) z ^ 2 ∂probability hc hm hM hn hE (e j)) = 1)
    {L : ℝ} (hL : Tendsto (fun j => firstValue hc hm hM hn hE (e j)) atTop (𝓝 L)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ j,
      (∫ z, scalarMap (weight hc hm hM hn hE (e j)) (F j) z ^ 2 ∂probability hc hm hM hn hE (e j)) ≤ B ∧
      (∫ z, ‖gradientMap (weight hc hm hM hn hE (e j)) (F j) z‖ ^ 2 ∂probability hc hm hM hn hE (e j)) ≤ B := by
  obtain ⟨M, hMb⟩ := (Metric.isBounded_range_of_tendsto (fun j => firstValue hc hm hM hn hE (e j)) hL).exists_norm_le
  refine ⟨max 1 M, (by positivity), fun j => ?_⟩
  rw [hunit j, first_eigen_probability_energy hc hm hM hn hE (e j) (hF j) (hunit j)]
  exact ⟨le_max_left _ _, ((le_abs_self _).trans (hMb _ (mem_range_self j))).trans (le_max_right _ _)⟩

theorem SpectralLimit.strong_limit_sign {lam : ℝ} {u : graph V}
    (hs : SpectralLimit hc hm hM hn hE V lam u)
    (e : ℕ → ℝ) (heℓ : Tendsto e atTop atTop)
    (F : ∀ j, graph (weight hc hm hM hn hE (e j)))
    (hF : ∀ j, IsFormEigenfunction (weight hc hm hM hn hE (e j)) (firstValue hc hm hM hn hE (e j)) (F j))
    (hunit : ∀ j, (∫ z, scalarMap (weight hc hm hM hn hE (e j)) (F j) z ^ 2 ∂probability hc hm hM hn hE (e j)) = 1)
    {f : ScalarL2 V}
    (hf : Tendsto (fun j => scalarMap V (coreRestriction hc hm hM hn hE V (e j) (F j))) atTop (𝓝 f)) :
    f = scalarMap V u ∨ f = -scalarMap V u := by
  obtain ⟨φ, hφ, hsign⟩ := hs.signed e heℓ F hF hunit
  rcases hsign with h | h
  · exact Or.inl (tendsto_nhds_unique (hf.comp hφ.tendsto_atTop) h)
  · exact Or.inr (tendsto_nhds_unique (hf.comp hφ.tendsto_atTop) h)

theorem eventually_simple [IsProbabilityMeasure V.measure] {a : ℝ} (ha : 0 < a)
    (hscale : coreDensity E =ᵐ[volume.restrict (CorePotential.core n)] (fun z => a * (V.density z : ℝ)))
    (hEV : ConvexOn ℝ univ E) (he : ∀ z, E (Cylinder.reflection n z) = E z)
    (hP : ∀ z ∈ closure (CorePotential.core n), 0 ≤ E z)
    {lam : ℝ} {u : graph V} (hs : SpectralLimit hc hm hM hn hE V lam u) (hnu : ‖scalarMap V u‖ = 1) :
    ∀ᶠ ell : ℝ in atTop, Module.finrank ℝ (Variational.formEigenspace (scalarMap (weight hc hm hM hn hE ell))
      (firstValue hc hm hM hn hE ell)) = 1 := by
  by_contra h
  have hfreq : ∃ᶠ ell : ℝ in atTop, Module.finrank ℝ (Variational.formEigenspace (scalarMap (weight hc hm hM hn hE ell))
      (firstValue hc hm hM hn hE ell)) ≠ 1 := by simpa only [Filter.Frequently, not_not] using h
  obtain ⟨e, heℓ, hefail⟩ := exists_seq_forall_of_frequently hfreq
  choose F G hF hG hunitF hunitG horth using (fun j => probability_orthonormal_first_exists hc hm hM hn hE (e j) (hefail j))
  have hL := hs.eigenvalues.comp heℓ
  have hBF := unit_eigenfamily_bounded hc hm hM hn hE e F hF hunitF hL
  have hBG := unit_eigenfamily_bounded hc hm hM hn hE e G hG hunitG hL
  have hortht : Tendsto (fun j => ∫ z, scalarMap (weight hc hm hM hn hE (e j)) (F j) z *
      scalarMap (weight hc hm hM hn hE (e j)) (G j) z ∂probability hc hm hM hn hE (e j)) atTop (𝓝 0) := by
    simpa only [horth] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
  obtain ⟨f, g, φ, hφ, hf, hg, _, _, _, _, hfg⟩ := core_compactness_orthogonal hc hm hM hn hE V ha hscale hEV he hP e heℓ
    F G hBF hBG hunitF hunitG
    (fun j => first_eigen_probability_mean hc hm hM hn hE (e j) (hF j))
    (fun j => first_eigen_probability_mean hc hm hM hn hE (e j) (hG j)) hortht
  have hfs := hs.strong_limit_sign hc hm hM hn hE V (fun j => e (φ j)) (heℓ.comp hφ.tendsto_atTop)
    (fun j => F (φ j)) (fun j => hF (φ j)) (fun j => hunitF (φ j)) hf
  have hgs := hs.strong_limit_sign hc hm hM hn hE V (fun j => e (φ j)) (heℓ.comp hφ.tendsto_atTop)
    (fun j => G (φ j)) (fun j => hG (φ j)) (fun j => hunitG (φ j)) hg
  rcases hfs with hfs | hfs <;> rcases hgs with hgs | hgs <;>
    simp only [hfs, hgs, inner_neg_left, inner_neg_right, real_inner_self_eq_norm_sq, hnu, one_pow] at hfg <;>
    norm_num at hfg

end HotSpots.Wing
