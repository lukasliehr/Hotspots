import HotSpots.Wings.SpectralLimit.WingSimplicity
import HotSpots.Wings.SpectralLimit.WingCoreReflection
import HotSpots.Wings.SpectralLimit.FormInvolutionParity

/-! Exact reflection and nonzero signed core limits exclude even first wing eigenfunctions on every real tail. -/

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
  (hsym : (fun z => V.density (reflection n z)) =ᵐ[volume.restrict (CorePotential.core n)] V.density)

theorem first_eigen_parity (ell : ℝ)
    (hdim : Module.finrank ℝ (Variational.formEigenspace (scalarMap (weight hc hm hM hn hE ell))
      (firstValue hc hm hM hn hE ell)) = 1)
    {F : graph (weight hc hm hM hn hE ell)}
    (hF : IsFormEigenfunction (weight hc hm hM hn hE ell) (firstValue hc hm hM hn hE ell) F) :
    reflectGraph hc hm hM hn hE he ell F = F ∨ reflectGraph hc hm hM hn hE he ell F = -F :=
  Variational.simple_involution_parity (scalarMap (weight hc hm hM hn hE ell))
    (reflectGraph hc hm hM hn hE he ell).toContinuousLinearMap (reflectGraph_involutive hc hm hM hn hE he ell)
    hdim hF (reflectGraph_eigen hc hm hM hn hE he ell hF)

theorem eventually_no_even {lam : ℝ} {u : graph V}
    (hs : SpectralLimit hc hm hM hn hE V lam u) (hnu : ‖scalarMap V u‖ = 1)
    (hodd : weightedGraphReflection V hsym u = -u) :
    ∀ᶠ ell : ℝ in atTop, ∀ F : graph (weight hc hm hM hn hE ell),
      IsFormEigenfunction (weight hc hm hM hn hE ell) (firstValue hc hm hM hn hE ell) F →
      reflectGraph hc hm hM hn hE he ell F ≠ F := by
  by_contra h
  have hfreq : ∃ᶠ ell : ℝ in atTop, ¬ (∀ F : graph (weight hc hm hM hn hE ell),
      IsFormEigenfunction (weight hc hm hM hn hE ell) (firstValue hc hm hM hn hE ell) F →
      reflectGraph hc hm hM hn hE he ell F ≠ F) := by
    simpa only [Filter.Frequently, not_not] using h
  obtain ⟨e, heℓ, hefail⟩ := exists_seq_forall_of_frequently hfreq
  have hex (j : ℕ) : ∃ F : graph (weight hc hm hM hn hE (e j)),
      IsFormEigenfunction (weight hc hm hM hn hE (e j)) (firstValue hc hm hM hn hE (e j)) F ∧
      reflectGraph hc hm hM hn hE he (e j) F = F := by
    simpa only [not_forall, not_not, exists_prop] using hefail j
  choose F hF hFe using hex
  let G (j : ℕ) := probabilityNormalizeEigen (weight hc hm hM hn hE (e j)) (F j)
  have hG (j : ℕ) : IsFormEigenfunction (weight hc hm hM hn hE (e j)) (firstValue hc hm hM hn hE (e j)) (G j) :=
    probabilityNormalizeEigen_eigen _ (open_domain_measure_ne_zero (Wing.domain_open n m) (Wing.domain_nonempty hn hm)) (hF j)
  have hunit (j : ℕ) : (∫ z, scalarMap (weight hc hm hM hn hE (e j)) (G j) z ^ 2 ∂probability hc hm hM hn hE (e j)) = 1 :=
    probabilityNormalizeEigen_unit _ (open_domain_measure_ne_zero (Wing.domain_open n m) (Wing.domain_nonempty hn hm)) (hF j)
  have hGe (j : ℕ) : reflectGraph hc hm hM hn hE he (e j) (G j) = G j := by
    simp only [G, probabilityNormalizeEigen, normalizeEigen, map_smul, hFe]
  have huodd : scalarReflection V hsym (scalarMap V u) = -scalarMap V u := by
    exact (scalarReflection_graph V hsym u).trans
      ((congrArg (scalarMap V) hodd).trans ((scalarMap V).map_neg u))
  have hnot := Variational.odd_unit_not_fixed (scalarReflection V hsym).toContinuousLinearMap hnu huodd
  obtain ⟨φ, hφ, hsign⟩ := hs.signed e heℓ G hG hunit
  rcases hsign with hsign | hsign
  · have hev := core_even_limit hc hm hM hn hE he V hsym (fun j => e (φ j)) (fun j => G (φ j)) (fun j => hGe (φ j)) hsign
    exact hnot.1 hev
  · have hev := core_even_limit hc hm hM hn hE he V hsym (fun j => e (φ j)) (fun j => G (φ j)) (fun j => hGe (φ j)) hsign
    exact hnot.2 hev

theorem eventually_simple_odd [IsProbabilityMeasure V.measure] {a : ℝ} (ha : 0 < a)
    (hscale : coreDensity E =ᵐ[volume.restrict (CorePotential.core n)] (fun z => a * (V.density z : ℝ)))
    (hEV : ConvexOn ℝ univ E) (hP : ∀ z ∈ closure (CorePotential.core n), 0 ≤ E z)
    {lam : ℝ} {u : graph V} (hs : SpectralLimit hc hm hM hn hE V lam u) (hnu : ‖scalarMap V u‖ = 1)
    (hodd : weightedGraphReflection V hsym u = -u) :
    ∀ᶠ ell : ℝ in atTop,
      Module.finrank ℝ (Variational.formEigenspace (scalarMap (weight hc hm hM hn hE ell)) (firstValue hc hm hM hn hE ell)) = 1 ∧
      ∀ F : graph (weight hc hm hM hn hE ell),
        IsFormEigenfunction (weight hc hm hM hn hE ell) (firstValue hc hm hM hn hE ell) F →
        reflectGraph hc hm hM hn hE he ell F = -F := by
  filter_upwards [eventually_simple hc hm hM hn hE V ha hscale hEV he hP hs hnu,
    eventually_no_even hc hm hM hn hE he V hsym hs hnu hodd] with ell hsimple hno
  exact ⟨hsimple, fun F hF => (first_eigen_parity hc hm hM hn hE he ell hsimple hF).resolve_left (hno F hF)⟩

end HotSpots.Wing
