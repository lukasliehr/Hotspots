import HotSpots.Barrel.RadialSpectrum.ChangingSpectralReduction
import HotSpots.Wings.SpectralLimit.CoreRayleighEquality

/-! Simple base eigenspaces identify every cluster as one of two signs;
positive correlation selects the full strong scalar limit. -/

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

theorem signed_cluster (e : ℕ → ℕ) (he : Tendsto e atTop atTop)
    (F : ∀ j, graph (W (e j)))
    (hF : ∀ j, IsFormEigenfunction (W (e j)) (A.value (e j)) (F j))
    (hn : ∀ j, ‖scalarMap (W (e j)) (F j)‖ = 1) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      (Tendsto (fun j => scalarMap V (A.average (e (φ j)) (F (φ j)))) atTop (𝓝 (scalarMap V u)) ∨
       Tendsto (fun j => scalarMap V (A.average (e (φ j)) (F (φ j)))) atTop (𝓝 (-scalarMap V u))) := by
  obtain ⟨f, φ, hφ, hf, hnf, hmf, hef⟩ := A.cluster ho hc s e he F hF hn (hval.comp he)
  have heq : energy V f f = lam := by
    have hl := hmin f hmf
    rw [hnf, one_pow, mul_one] at hl
    exact le_antisymm hef hl
  have hfe := form_eigen_of_mean_zero_rayleigh_equality V lam f
    (fun v hv => hmin v (by rwa [meanMap_probability] at hv))
    (by rwa [meanMap_probability]) hnf heq
  rcases Variational.unit_eigen_eq_or_neg (scalarMap V) hsimple hu hfe hnu hnf with h | h
  · exact ⟨φ, hφ, Or.inl (by simpa only [h] using hf)⟩
  · exact ⟨φ, hφ, Or.inr (by simpa only [h, map_neg] using hf)⟩

theorem oriented_tendsto (F : ∀ j, graph (W j))
    (hF : ∀ j, IsFormEigenfunction (W j) (A.value j) (F j))
    (hn : ∀ j, ‖scalarMap (W j) (F j)‖ = 1)
    (hcor : ∀ᶠ j in atTop, 0 < inner ℝ (scalarMap V (A.average j (F j))) (scalarMap V u)) :
    Tendsto (fun j => scalarMap V (A.average j (F j))) atTop (𝓝 (scalarMap V u)) := by
  apply tendsto_of_subseq_tendsto
  intro e he
  obtain ⟨φ, hφ, hsign⟩ := A.signed_cluster ho hc s hmin hval u hu hnu hsimple
    e he (fun j => F (e j)) (fun j => hF (e j)) (fun j => hn (e j))
  rcases hsign with h | h
  · exact ⟨φ, h⟩
  · have ht : Tendsto (fun j => inner ℝ (scalarMap V (A.average (e (φ j)) (F (e (φ j)))))
        (scalarMap V u)) atTop (𝓝 (-1 : ℝ)) := by
      simpa only [inner_neg_left, real_inner_self_eq_norm_sq, hnu, one_pow] using
        Tendsto.inner (𝕜 := ℝ) h (tendsto_const_nhds (x := scalarMap V u))
    have hn0 : 0 ≤ (-1 : ℝ) := le_of_tendsto_of_tendsto tendsto_const_nhds ht
      (((he.comp hφ.tendsto_atTop).eventually hcor).mono fun _ h => h.le)
    norm_num at hn0

theorem eventually_correlation_nonzero :
    ∀ᶠ j in atTop, ∀ F : graph (W j), IsFormEigenfunction (W j) (A.value j) F →
      ‖scalarMap (W j) F‖ = 1 → inner ℝ (scalarMap V (A.average j F)) (scalarMap V u) ≠ 0 := by
  classical
  by_contra h
  have hf : ∃ᶠ j in atTop, ¬ (∀ F : graph (W j), IsFormEigenfunction (W j) (A.value j) F →
      ‖scalarMap (W j) F‖ = 1 → inner ℝ (scalarMap V (A.average j F)) (scalarMap V u) ≠ 0) := by
    simpa only [Filter.Frequently, not_not] using h
  obtain ⟨e, he, hfail⟩ := exists_seq_forall_of_frequently hf
  have hchoose (j : ℕ) : ∃ F : graph (W (e j)), IsFormEigenfunction (W (e j)) (A.value (e j)) F ∧
      ‖scalarMap (W (e j)) F‖ = 1 ∧ inner ℝ (scalarMap V (A.average (e j) F)) (scalarMap V u) = 0 := by
    simpa only [not_forall, Classical.not_imp, not_not, exists_prop] using hfail j
  choose F hF hn horth using hchoose
  obtain ⟨φ, hφ, hsign⟩ := A.signed_cluster ho hc s hmin hval u hu hnu hsimple e he F hF hn
  have hz : Tendsto (fun j => inner ℝ (scalarMap V (A.average (e (φ j)) (F (φ j))))
      (scalarMap V u)) atTop (𝓝 0) := by
    simpa only [horth] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
  rcases hsign with h | h
  · have ht := Tendsto.inner (𝕜 := ℝ) h (tendsto_const_nhds (x := scalarMap V u))
    have heq := tendsto_nhds_unique ht hz
    norm_num only [real_inner_self_eq_norm_sq, hnu, one_pow] at heq
  · have ht := Tendsto.inner (𝕜 := ℝ) h (tendsto_const_nhds (x := scalarMap V u))
    have heq := tendsto_nhds_unique ht hz
    norm_num only [inner_neg_left, real_inner_self_eq_norm_sq, hnu, one_pow, neg_eq_zero] at heq

end HotSpots.WeightedSobolev.AverageSpectralData
