import HotSpots.Sobolev.Approximation.BoundedGradientApproximation
import HotSpots.Sobolev.Approximation.ConvexUniformCauchy
import HotSpots.Sobolev.Approximation.UniformL2Limit
import HotSpots.Heat.Ultracontractivity.ClosureEssentialNorm
import HotSpots.Wings.Confinement.SlabAffine

/-! Construction and uniqueness of the continuous closure representative from an actual
essential weak-gradient bound, including its essential norm under equivalent weights. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Metric Filter
open scoped Topology NNReal ENNReal

namespace HotSpots.Sobolev

variable {d : ℕ} {K : Set (Space d)}

theorem exists_lipschitz_representative
    (ho : IsOpen K) (hb : Bornology.IsBounded K) (hc : Convex ℝ K) (hn : K.Nonempty)
    {f : Space d → ℝ} {G : Space d → Space d} (hf : HasH1Gradient K f G)
    {L : ℝ≥0} (hG : ∀ᵐ x ∂volume.restrict K, ‖G x‖ ≤ (L : ℝ)) :
    ∃ F : Space d → ℝ, LipschitzOnWith L F (closure K) ∧ f =ᵐ[volume.restrict K] F := by
  let : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hb.measure_lt_top (μ := volume)⟩
  obtain ⟨u, hu, hs, ht⟩ := exists_bounded_smooth_graph_approximation ho hb hc hn hf L.coe_nonneg hG
  have hLip (n : ℕ) : LipschitzOnWith L (u n) (closure K) :=
    lipschitzOn_of_gradient_bound hc.closure (hs n).1 (hs n).2.2
  have hscalar := toLp_tendsto_of_integral_error (fun n => (hu n).1) hf.1
    (component_errors_tendsto hu hf ht).1
  have hCauchy := ConvexDomain.uniformCauchySeqOn_of_l2_cauchy ho hb hc hn hLip
    (fun n => (hu n).1) hscalar.cauchySeq
  obtain ⟨F, hF, hlim⟩ := ConvexDomain.exists_uniform_lipschitz_limit hLip hCauchy
  have hFm : MemLp F 2 (volume.restrict K) := memLp_of_continuousOn_closure ho hb hF.continuousOn
  have hlimLp := toLp_tendsto_of_uniform ho.measurableSet (fun n => (hu n).1) hFm
    (hlim.mono subset_closure)
  have he : hf.1.toLp f = hFm.toLp F := tendsto_nhds_unique hscalar hlimLp
  refine ⟨F, hF, hf.1.coeFn_toLp.symm.trans ?_⟩
  rw [he]
  exact hFm.coeFn_toLp

theorem lipschitz_representative_unique (ho : IsOpen K)
    {f F H : Space d → ℝ} (hF : ContinuousOn F (closure K))
    (hH : ContinuousOn H (closure K))
    (hfF : f =ᵐ[volume.restrict K] F) (hfH : f =ᵐ[volume.restrict K] H) :
    EqOn F H (closure K) :=
  DomainBasics.continuous_representatives_agree ho hF hH (hfF.symm.trans hfH)

end HotSpots.Sobolev

namespace HotSpots.BoundedWeight

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

def one (μ : Measure α) : BoundedWeight μ where
  density := fun _ => 1
  measurable := aemeasurable_const
  lower := 1
  upper := 1
  lower_pos := zero_lt_one
  lower_bound := Eventually.of_forall fun _ => le_rfl
  upper_bound := Eventually.of_forall fun _ => le_rfl

@[simp] theorem one_measure (μ : Measure α) : (one μ).measure = μ := by
  simp [measure, one]

theorem eLpNorm_top_eq (W : BoundedWeight μ) {E : Type*} [NormedAddCommGroup E] (f : α → E) :
    eLpNorm f (⊤ : ENNReal) W.measure = eLpNorm f (⊤ : ENNReal) μ := by
  simp only [eLpNorm_exponent_top]
  exact le_antisymm (eLpNormEssSup_mono_measure f W.absolutelyContinuous)
    (eLpNormEssSup_mono_measure f W.base_absolutelyContinuous)

end HotSpots.BoundedWeight

namespace HotSpots.WeightedSobolev

variable {d : ℕ} {K : Set (Space d)}

theorem continuous_closure_essential_norm_raw (W : Weight K)
    (ho : IsOpen K) (hb : Bornology.IsBounded K) (hn : K.Nonempty)
    {f F : Space d → ℝ} (hf : MemLp f 2 (volume.restrict K))
    (hF : ContinuousOn F (closure K)) (hrep : f =ᵐ[volume.restrict K] F) :
    MemLp f (⊤ : ENNReal) W.measure ∧
      maxOn (closure K) (fun x => ‖F x‖) = (eLpNorm f (⊤ : ENNReal) W.measure).toReal := by
  have hfw : MemLp f 2 W.measure := W.memLp_iff.mpr hf
  have hresult := continuous_closure_essential_norm W ho hb hn (hfw.toLp f) hF
    (hfw.coeFn_toLp.trans (W.ae_iff.mpr hrep))
  exact ⟨(memLp_congr_ae hfw.coeFn_toLp).mp hresult.1,
    hresult.2.trans (congrArg ENNReal.toReal (eLpNorm_congr_ae hfw.coeFn_toLp))⟩

end HotSpots.WeightedSobolev

namespace HotSpots.Sobolev

variable {d : ℕ} {K : Set (Space d)}

theorem bounded_gradient_representative
    (ho : IsOpen K) (hb : Bornology.IsBounded K) (hc : Convex ℝ K) (hn : K.Nonempty)
    {f : Space d → ℝ} {G : Space d → Space d} (hf : HasH1Gradient K f G)
    {L : ℝ≥0} (hG : ∀ᵐ x ∂volume.restrict K, ‖G x‖ ≤ (L : ℝ)) :
    ∃ F : Space d → ℝ, LipschitzOnWith L F (closure K) ∧ f =ᵐ[volume.restrict K] F ∧
      (∀ H : Space d → ℝ, ContinuousOn H (closure K) → f =ᵐ[volume.restrict K] H →
        EqOn F H (closure K)) ∧
      MemLp f (⊤ : ENNReal) (volume.restrict K) ∧
      maxOn (closure K) (fun x => ‖F x‖) = (eLpNorm f (⊤ : ENNReal) (volume.restrict K)).toReal ∧
      (∀ W : WeightedSobolev.Weight K, f =ᵐ[W.measure] F ∧
        MemLp f (⊤ : ENNReal) W.measure ∧
        maxOn (closure K) (fun x => ‖F x‖) = (eLpNorm f (⊤ : ENNReal) W.measure).toReal) := by
  obtain ⟨F, hF, hrep⟩ := exists_lipschitz_representative ho hb hc hn hf hG
  have hw (W : WeightedSobolev.Weight K) :=
    WeightedSobolev.continuous_closure_essential_norm_raw W ho hb hn hf.1 hF.continuousOn hrep
  have hbase := hw (BoundedWeight.one (volume.restrict K))
  rw [BoundedWeight.one_measure] at hbase
  exact ⟨F, hF, hrep, fun H hH hrepH =>
    lipschitz_representative_unique ho hF.continuousOn hH hrep hrepH,
    hbase.1, hbase.2, fun W => ⟨W.ae_iff.mpr hrep, hw W⟩⟩

end HotSpots.Sobolev
