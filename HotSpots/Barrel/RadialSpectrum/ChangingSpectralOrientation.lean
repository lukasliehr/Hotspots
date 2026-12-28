import HotSpots.Barrel.RadialSpectrum.ChangingSpectralSimplicity

/-! A consistent positive-correlation choice of actual probability-unit
eigenfunctions exists and has the asserted full scalar limit. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Metric
open scoped Topology NNReal ENNReal

namespace HotSpots.WeightedSobolev.AverageSpectralData

variable {k : ℕ} {D : Set (Space k)} {V : Weight D}
  {d : ℕ → ℕ} {U : ∀ j, Set (Space (d j))} {W : ∀ j, Weight (U j)}
  (A : AverageSpectralData V d U W)
  [IsProbabilityMeasure V.measure] [IsFiniteMeasure (volume.restrict D)]
  (ho : IsOpen D) (hc : IsCompactOperator (scalarMap V))
  (s : CompactSpectrum.OrderedData (Variational.resolvent (scalarMap V)))
  {lam : ℝ}
  (hmin : ∀ f : graph V, (∫ x, scalarMap V f x ∂V.measure) = 0 → lam * ‖scalarMap V f‖ ^ 2 ≤ energy V f f)
  (hval : Tendsto A.value atTop (𝓝 lam))
  (u : graph V) (hu : IsFormEigenfunction V lam u) (hnu : ‖scalarMap V u‖ = 1)
  (hsimple : Module.finrank ℝ (Variational.formEigenspace (scalarMap V) lam) = 1)

include ho hc s hmin hval hu hnu hsimple

theorem exists_oriented_limit
    (hneg : ∀ j (F : graph (W j)), scalarMap V (A.average j (-F)) = -scalarMap V (A.average j F)) :
    ∃ F : ∀ j, graph (W j),
      (∀ j, IsFormEigenfunction (W j) (A.value j) (F j) ∧ ‖scalarMap (W j) (F j)‖ = 1) ∧
      (∀ᶠ j in atTop, 0 < inner ℝ (scalarMap V (A.average j (F j))) (scalarMap V u)) ∧
      Tendsto (fun j => scalarMap V (A.average j (F j))) atTop (𝓝 (scalarMap V u)) := by
  classical
  choose F hF hn using A.unit_exists
  let G : ∀ j, graph (W j) := fun j => if 0 < inner ℝ (scalarMap V (A.average j (F j))) (scalarMap V u) then F j else -F j
  have hG (j : ℕ) : IsFormEigenfunction (W j) (A.value j) (G j) ∧ ‖scalarMap (W j) (G j)‖ = 1 := by
    dsimp only [G]
    split_ifs
    · exact ⟨hF j, hn j⟩
    · constructor
      · simpa only [neg_one_smul] using form_eigen_smul (W j) (hF j) (by norm_num : (-1 : ℝ) ≠ 0)
      · simpa only [map_neg, norm_neg] using hn j
  have hcor : ∀ᶠ j in atTop, 0 < inner ℝ (scalarMap V (A.average j (G j))) (scalarMap V u) := by
    filter_upwards [A.eventually_correlation_nonzero ho hc s hmin hval u hu hnu hsimple] with j hj
    have hnz := hj (F j) (hF j) (hn j)
    dsimp only [G]
    split_ifs with h
    · exact h
    · rw [hneg, inner_neg_left]
      exact neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt h) hnz)
  exact ⟨G, hG, hcor, A.oriented_tendsto ho hc s hmin hval u hu hnu hsimple G
    (fun j => (hG j).1) (fun j => (hG j).2) hcor⟩

end HotSpots.WeightedSobolev.AverageSpectralData
