import HotSpots.Regularity.SmoothHeat.LocalPotentialClassicalRealization
import HotSpots.Regularity.SmoothHeat.PositiveHeatJetCompatibility
import HotSpots.Regularity.SmoothHeat.RegularSublevelHeatOrder
import HotSpots.Heat.Ultracontractivity.ClosureEssentialNorm

/-! One unique closure representative, smooth to every finite joint order,
with compatible finite-order extensions and the actual classical equations. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter Laplacian
open scoped Topology ContDiff NNReal

namespace HotSpots
open WeightedSobolev ClassicalPDE

theorem positive_heat_essential_bound {d : ℕ} {D : Set (Space d)}
    (W : Weight D) (f : ScalarL2 W) (hf : MemLp f (⊤ : ENNReal) W.measure)
    {F : ℝ × Space d → ℝ}
    (hbound : ∀ M : ℝ, (∀ᵐ x ∂W.measure, ‖f x‖ ≤ M) →
      ∀ t : ℝ, 0 < t → ∀ x ∈ closure D, ‖F (t, x)‖ ≤ M) :
    ∀ t : ℝ, 0 < t → ∀ x ∈ closure D,
      ‖F (t, x)‖ ≤ (eLpNorm f (⊤ : ENNReal) W.measure).toReal := by
  apply hbound
  filter_upwards [ae_le_eLpNormEssSup (f := ⇑f)] with x hx
  simpa only [eLpNorm_exponent_top, toReal_enorm] using ENNReal.toReal_mono hf.2.ne hx

theorem positive_heat_representative_unique {d : ℕ} {D : Set (Space d)}
    (hD : IsOpen D) (W : Weight D) {F G : ℝ × Space d → ℝ}
    (u : ℝ≥0 → ScalarL2 W)
    (hF : ∀ t : ℝ, 0 < t → ContinuousOn (spatialSlice F t) (closure D))
    (hG : ∀ t : ℝ, 0 < t → ContinuousOn (spatialSlice G t) (closure D))
    (hrF : ∀ t : ℝ≥0, 0 < t → u t =ᵐ[W.measure] spatialSlice F t)
    (hrG : ∀ t : ℝ≥0, 0 < t → u t =ᵐ[W.measure] spatialSlice G t) :
    ∀ t : ℝ, 0 < t → EqOn (spatialSlice G t) (spatialSlice F t) (closure D) := by
  intro t ht
  let τ : ℝ≥0 := ⟨t, ht.le⟩
  have hτ : 0 < τ := ht
  exact DomainBasics.continuous_representatives_agree hD (hG t ht) (hF t ht)
    (W.ae_iff.mp ((hrG τ hτ).symm.trans (hrF τ hτ)))

theorem spectral_compatible_classical_heat
    {n : ℕ} {q U : Space (n + 1) → ℝ} {c : ℝ} {O : Set (Space (n + 1))}
    (hq : ContDiff ℝ ∞ q) (hb : Bornology.IsBounded {y | q y < c})
    (hr : ∀ x, q x = c → gradient q x ≠ 0)
    (hO : IsOpen O) (hDO : closure {y | q y < c} ⊆ O) (hU : ContDiffOn ℝ ∞ U O)
    (W : Weight {y | q y < c})
    (hdensity : (fun x => (W.density x : ℝ)) =ᵐ[volume.restrict {y | q y < c}]
      (fun x => Real.exp (-U x)))
    (s : CompactSpectrum.OrderedData (Variational.resolvent (WeightedSobolev.scalarMap W)))
    (f : ScalarL2 W) :
    ∃ F : ℝ × Space (n + 1) → ℝ,
      ContDiffOn ℝ ∞ F (Ioi 0 ×ˢ closure {y | q y < c}) ∧
      (∀ t : ℝ, 0 < t → ∀ x, q x < c →
        directional timeDirection F (t, x) = (Δ (spatialSlice F t)) x -
          inner ℝ (gradient U x) (gradient (spatialSlice F t) x)) ∧
      (∀ t : ℝ, 0 < t → ∀ x, q x = c →
        inner ℝ (gradient (spatialSlice F t) x)
          (NormalCoordinates.unitNormal (gradient q x)) = 0) ∧
      (∀ t : ℝ≥0, 0 < t →
        Spectral.heat s.basis (Variational.formValue (WeightedSobolev.scalarMap W) s)
          (Variational.formValue_nonneg _ s (scalarMap_norm_le_one W)) t f =ᵐ[W.measure]
            spatialSlice F t) ∧
      (∀ K : ℕ, ∃ G : ℝ × Space (n + 1) → ℝ,
        ContDiffOn ℝ K G {p | 0 < p.1} ∧
          EqOn G F (Ioi 0 ×ˢ closure {y | q y < c})) ∧
      (∀ M : ℝ, (∀ᵐ x ∂W.measure, ‖f x‖ ≤ M) →
        ∀ t : ℝ, 0 < t → ∀ x ∈ closure {y | q y < c}, ‖F (t, x)‖ ≤ M) := by
  obtain ⟨F, hF, hheat, hnormal, hrep⟩ :=
    local_potential_finite_classical_realization hq hb hr hO hDO hU W hdensity s 0 f
  have hD : IsOpen {y | q y < c} := isOpen_lt hq.continuous continuous_const
  have hext : ∀ K : ℕ, ∃ G : ℝ × Space (n + 1) → ℝ,
      ContDiffOn ℝ K G {p | 0 < p.1} ∧
        EqOn G F (Ioi 0 ×ˢ closure {y | q y < c}) := by
    intro K
    obtain ⟨G, hG, _, _, hrG⟩ :=
      local_potential_finite_classical_realization hq hb hr hO hDO hU W hdensity s K f
    refine ⟨G, hG, ?_⟩
    intro p hp
    exact positive_heat_representative_unique hD W _
      (fun t ht => (positive_cylinder_slice_continuous hF ht).continuousOn)
      (fun t ht => (positive_cylinder_slice_continuous hG ht).continuousOn)
      hrep hrG p.1 hp.1 hp.2
  refine ⟨F, ?_, hheat, hnormal, hrep, hext, ?_⟩
  · rw [contDiffOn_infty]
    intro K
    obtain ⟨G, hG, heG⟩ := hext K
    exact (hG.mono (fun _ hp => hp.1)).congr (fun p hp => (heG hp).symm)
  · intro M hf t ht x hx
    by_cases hn : ({y | q y < c} : Set _).Nonempty
    · let τ : ℝ≥0 := ⟨t, ht.le⟩
      have hτ : 0 < τ := ht
      have hbnd := regular_sublevel_heat_norm_le hq hb hr hn W s τ f M hf
      have hae : ∀ᵐ y ∂volume.restrict {y | q y < c}, ‖spatialSlice F t y‖ ≤ M := by
        apply W.ae_iff.mp
        filter_upwards [hrep τ hτ, hbnd] with y he hy
        rwa [he] at hy
      exact DomainBasics.closure_norm_le_of_ae hD
        (positive_cylinder_slice_continuous hF ht).continuousOn hae x hx
    · rw [Set.not_nonempty_iff_eq_empty.mp hn, closure_empty] at hx
      exact False.elim hx

end HotSpots
