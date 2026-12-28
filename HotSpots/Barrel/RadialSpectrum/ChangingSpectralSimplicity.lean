import HotSpots.Barrel.RadialSpectrum.ChangingSpectralSigns

/-! Two orthogonal first eigenfunctions would produce two orthogonal unit
limits in the same simple base eigenspace. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Metric
open scoped Topology NNReal ENNReal

namespace HotSpots.WeightedSobolev.AverageSpectralData

variable {k : ℕ} {D : Set (Space k)} {V : Weight D}
  {d : ℕ → ℕ} {U : ∀ j, Set (Space (d j))} {W : ∀ j, Weight (U j)}
  (A : AverageSpectralData V d U W)

theorem orthonormal_pair (j : ℕ) (ho : IsOpen (U j))
    (hdim : Module.finrank ℝ (Variational.formEigenspace (scalarMap (W j)) (A.value j)) ≠ 1) :
    ∃ F G : graph (W j), IsFormEigenfunction (W j) (A.value j) F ∧ IsFormEigenfunction (W j) (A.value j) G ∧
      ‖scalarMap (W j) F‖ = 1 ∧ ‖scalarMap (W j) G‖ = 1 ∧
      inner ℝ (scalarMap (W j) F) (scalarMap (W j) G) = 0 := by
  obtain ⟨F, hF, hnF⟩ := A.unit_exists j
  obtain ⟨G, hG, horth⟩ := Variational.exists_orthogonal_eigen (scalarMap (W j)) (scalarMap_injective (W j) ho) hF hdim
  refine ⟨F, normalizeEigen (W j) G, hF, normalizeEigen_eigen (W j) hG, hnF, normalizeEigen_norm (W j) hG, ?_⟩
  rw [normalizeEigen, map_smul, real_inner_smul_right, horth, mul_zero]

variable [IsProbabilityMeasure V.measure] [IsFiniteMeasure (volume.restrict D)]
  (ho : IsOpen D) (hc : IsCompactOperator (scalarMap V))
  (s : CompactSpectrum.OrderedData (Variational.resolvent (scalarMap V)))
  {lam : ℝ}
  (hmin : ∀ f : graph V, (∫ x, scalarMap V f x ∂V.measure) = 0 → lam * ‖scalarMap V f‖ ^ 2 ≤ energy V f f)
  (hval : Tendsto A.value atTop (𝓝 lam))
  (u : graph V) (hu : IsFormEigenfunction V lam u) (hnu : ‖scalarMap V u‖ = 1)
  (hsimple : Module.finrank ℝ (Variational.formEigenspace (scalarMap V) lam) = 1)

include ho hc s hmin hval hu hnu hsimple

theorem eventually_simple (hopen : ∀ j, IsOpen (U j)) :
    ∀ᶠ j in atTop, Module.finrank ℝ (Variational.formEigenspace (scalarMap (W j)) (A.value j)) = 1 := by
  classical
  by_contra h
  have hfreq : ∃ᶠ j in atTop, Module.finrank ℝ (Variational.formEigenspace (scalarMap (W j)) (A.value j)) ≠ 1 := by
    simpa only [Filter.Frequently, not_not] using h
  obtain ⟨e, he, hfail⟩ := exists_seq_forall_of_frequently hfreq
  choose F G hF hG hnF hnG horth using fun j => A.orthonormal_pair (e j) (hopen (e j)) (hfail j)
  obtain ⟨φ, hφ, hfs⟩ := A.signed_cluster ho hc s hmin hval u hu hnu hsimple e he F hF hnF
  obtain ⟨ψ, hψ, hgs⟩ := A.signed_cluster ho hc s hmin hval u hu hnu hsimple
    (fun j => e (φ j)) (he.comp hφ.tendsto_atTop) (fun j => G (φ j)) (fun j => hG (φ j)) (fun j => hnG (φ j))
  let q : ℕ → ℕ := fun j => e (φ (ψ j))
  have hq : Tendsto q atTop atTop := (he.comp hφ.tendsto_atTop).comp hψ.tendsto_atTop
  let f : ℕ → ScalarL2 V := fun j => scalarMap V (A.average (q j) (F (φ (ψ j))))
  let g : ℕ → ScalarL2 V := fun j => scalarMap V (A.average (q j) (G (φ (ψ j))))
  have hzero : Tendsto (fun j => ∫ x, f j x * g j x
      ∂DensityPerturbation.measure (μ := V.measure) (A.density (q j))) atTop (𝓝 0) := by
    apply squeeze_zero_norm' (a := fun j => A.error (q j) * A.value (q j))
    · apply Eventually.of_forall
      intro j
      have h := A.pairing (q j) (F (φ (ψ j))) (G (φ (ψ j)))
        (hF _) (hG _) (hnF _) (hnG _)
      simpa only [f, g, q, horth, sub_zero, Real.norm_eq_abs] using h
    · simpa only [Function.comp_def, zero_mul] using (A.error_tendsto.comp hq).mul (hval.comp hq)
  have hlim {v w : ScalarL2 V} (hf : Tendsto f atTop (𝓝 v)) (hg : Tendsto g atTop (𝓝 w)) :
      inner ℝ v w = 0 := by
    have ht := DensityPerturbation.changing_pairing (fun j => A.density (q j))
      (fun j => A.measurable (q j)) (A.delta_tendsto.comp hq)
      (Eventually.of_forall fun j => ⟨(A.density_close (q j)).1, (A.density_close (q j)).2.2⟩) hf hg
    have h := tendsto_nhds_unique ht hzero
    rwa [← scalar_inner_integral V] at h
  rcases hfs with hfs | hfs <;> rcases hgs with hgs | hgs
  · have hz := hlim (hfs.comp hψ.tendsto_atTop) hgs
    norm_num only [real_inner_self_eq_norm_sq, hnu, one_pow] at hz
  · have hz := hlim (hfs.comp hψ.tendsto_atTop) hgs
    norm_num only [inner_neg_right, real_inner_self_eq_norm_sq, hnu, one_pow, neg_eq_zero] at hz
  · have hz := hlim (hfs.comp hψ.tendsto_atTop) hgs
    norm_num only [inner_neg_left, real_inner_self_eq_norm_sq, hnu, one_pow, neg_eq_zero] at hz
  · have hz := hlim (hfs.comp hψ.tendsto_atTop) hgs
    norm_num only [inner_neg_left, inner_neg_right, real_inner_self_eq_norm_sq, hnu, one_pow, neg_neg] at hz

end HotSpots.WeightedSobolev.AverageSpectralData
