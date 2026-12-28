import HotSpots.Barrel.RadialSpectrum.ChangingGraphCompactness
import HotSpots.Wings.SpectralLimit.FormRayleighEquality
import HotSpots.Wings.SpectralLimit.FormOrthogonalEigenpair
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated

/-! Spectral compactness from quantitative radial-average data. Every map
lands in the actual fixed weak-gradient graph; no cluster conclusion is assumed. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Metric
open scoped Topology NNReal ENNReal

namespace HotSpots.WeightedSobolev

structure AverageSpectralData {k : ℕ} {D : Set (Space k)} (V : Weight D)
    (d : ℕ → ℕ) (U : ∀ j, Set (Space (d j))) (W : ∀ j, Weight (U j)) where
  value : ℕ → ℝ
  average : ∀ j, graph (W j) → graph V
  density : ℕ → Space k → ℝ≥0
  measurable : ∀ j, AEMeasurable (density j) V.measure
  delta : ℕ → ℝ
  delta_tendsto : Tendsto delta atTop (𝓝 0)
  density_close : ∀ j, 0 ≤ delta j ∧ delta j ≤ 1 / 2 ∧
    ∀ᵐ x ∂V.measure, |(density j x : ℝ) - 1| ≤ delta j
  error : ℕ → ℝ
  error_tendsto : Tendsto error atTop (𝓝 0)
  factor : ℕ → ℝ
  factor_tendsto : Tendsto factor atTop (𝓝 1)
  unit_exists : ∀ j, ∃ u : graph (W j), IsFormEigenfunction (W j) (value j) u ∧ ‖scalarMap (W j) u‖ = 1
  estimates : ∀ j (u : graph (W j)), IsFormEigenfunction (W j) (value j) u → ‖scalarMap (W j) u‖ = 1 →
    (∫ x, scalarMap V (average j u) x ∂DensityPerturbation.measure (μ := V.measure) (density j)) = 0 ∧
    (∫ x, scalarMap V (average j u) x ^ 2 ∂DensityPerturbation.measure (μ := V.measure) (density j)) ≤ 1 ∧
    1 - (∫ x, scalarMap V (average j u) x ^ 2 ∂DensityPerturbation.measure (μ := V.measure) (density j)) ≤ error j * value j ∧
    (∫ x, ‖gradientMap V (average j u) x‖ ^ 2 ∂DensityPerturbation.measure (μ := V.measure) (density j)) ≤ factor j * value j
  pairing : ∀ j (u v : graph (W j)),
    IsFormEigenfunction (W j) (value j) u → IsFormEigenfunction (W j) (value j) v →
    ‖scalarMap (W j) u‖ = 1 → ‖scalarMap (W j) v‖ = 1 →
    |(∫ x, scalarMap V (average j u) x * scalarMap V (average j v) x
      ∂DensityPerturbation.measure (μ := V.measure) (density j)) -
        inner ℝ (scalarMap (W j) u) (scalarMap (W j) v)| ≤ error j * value j

namespace AverageSpectralData

variable {k : ℕ} {D : Set (Space k)} {V : Weight D}
  {d : ℕ → ℕ} {U : ∀ j, Set (Space (d j))} {W : ∀ j, Weight (U j)}
  (A : AverageSpectralData V d U W)

theorem value_nonneg (j : ℕ) : 0 ≤ A.value j := by
  obtain ⟨u, hu, hn⟩ := A.unit_exists j
  have h := energy_nonneg (W j) u
  simpa only [form_eigen_energy (W j) hu, hn, one_pow, mul_one] using h

variable [IsProbabilityMeasure V.measure] (ho : IsOpen D)
  (hc : IsCompactOperator (scalarMap V))
  (s : CompactSpectrum.OrderedData (Variational.resolvent (scalarMap V)))

include ho hc s

theorem cluster (e : ℕ → ℕ) (he : Tendsto e atTop atTop)
    (F : ∀ j, graph (W (e j)))
    (hF : ∀ j, IsFormEigenfunction (W (e j)) (A.value (e j)) (F j))
    (hn : ∀ j, ‖scalarMap (W (e j)) (F j)‖ = 1)
    {L : ℝ} (hL : Tendsto (fun j => A.value (e j)) atTop (𝓝 L)) :
    ∃ f : graph V, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun j => scalarMap V (A.average (e (φ j)) (F (φ j)))) atTop (𝓝 (scalarMap V f)) ∧
      ‖scalarMap V f‖ = 1 ∧ (∫ x, scalarMap V f x ∂V.measure) = 0 ∧ energy V f f ≤ L := by
  have hest := fun j => A.estimates (e j) (F j) (hF j) (hn j)
  have hdif : Tendsto (fun j => 1 - (∫ x, scalarMap V (A.average (e j) (F j)) x ^ 2
      ∂DensityPerturbation.measure (μ := V.measure) (A.density (e j)))) atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun j => sub_nonneg.mpr (hest j).2.1)
      (Eventually.of_forall fun j => (hest j).2.2.1)
    simpa only [Function.comp_def, zero_mul] using (A.error_tendsto.comp he).mul hL
  have hunit : Tendsto (fun j => ∫ x, scalarMap V (A.average (e j) (F j)) x ^ 2
      ∂DensityPerturbation.measure (μ := V.measure) (A.density (e j))) atTop (𝓝 1) := by
    simpa only [sub_sub_cancel, sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hdif
  have hmean : Tendsto (fun j => ∫ x, scalarMap V (A.average (e j) (F j)) x
      ∂DensityPerturbation.measure (μ := V.measure) (A.density (e j))) atTop (𝓝 0) := by
    simpa only [(hest _).1] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
  have hb : Tendsto (fun j => A.factor (e j) * A.value (e j)) atTop (𝓝 L) := by
    simpa only [Function.comp_def, one_mul] using (A.factor_tendsto.comp he).mul hL
  exact changing_graph_compact_unit V (fun j => A.density (e j)) (fun j => A.measurable (e j))
    (A.delta_tendsto.comp he) (fun j => A.density_close (e j))
    (fun j => A.average (e j) (F j)) (fun j => (hest j).2.1) ho hc s hunit hmean hb
    (fun j => (hest j).2.2.2)

variable {lam : ℝ}
  (hmin : ∀ f : graph V, (∫ x, scalarMap V f x ∂V.measure) = 0 → lam * ‖scalarMap V f‖ ^ 2 ≤ energy V f f)

include hmin

theorem cluster_value_lower (e : ℕ → ℕ) (he : Tendsto e atTop atTop)
    {L : ℝ} (hL : Tendsto (fun j => A.value (e j)) atTop (𝓝 L)) : lam ≤ L := by
  choose F hF hn using fun j => A.unit_exists (e j)
  obtain ⟨f, _, _, _, hnf, hmf, hEf⟩ := A.cluster ho hc s e he F hF hn hL
  have h := hmin f hmf
  simpa only [hnf, one_pow, mul_one] using h.trans hEf

theorem eigenvalues_tendsto
    (hupper : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, A.value j < lam + ε) :
    Tendsto A.value atTop (𝓝 lam) := by
  apply tendsto_of_subseq_tendsto
  intro e he
  have hb : IsBoundedUnder (· ≤ ·) atTop (fun j => A.value (e j)) :=
    ⟨lam + 1, (he.eventually (hupper 1 (by norm_num))).mono fun _ hj => hj.le⟩
  obtain ⟨M, hM⟩ := hb.bddAbove_range
  obtain ⟨L, _, φ, hφ, hL⟩ := isCompact_Icc.tendsto_subseq
    (fun j => (show A.value (e j) ∈ Icc (0 : ℝ) M from ⟨A.value_nonneg _, hM (mem_range_self j)⟩))
  have hlow := A.cluster_value_lower ho hc s hmin (fun j => e (φ j)) (he.comp hφ.tendsto_atTop) hL
  have hhigh : L ≤ lam := by
    apply le_of_forall_pos_le_add
    intro ε hε
    exact le_of_tendsto hL (((he.comp hφ.tendsto_atTop).eventually (hupper ε hε)).mono fun _ hj => hj.le)
  have hEq := le_antisymm hhigh hlow
  exact ⟨φ, by simpa only [Function.comp_def, hEq] using hL⟩

end AverageSpectralData
end HotSpots.WeightedSobolev
