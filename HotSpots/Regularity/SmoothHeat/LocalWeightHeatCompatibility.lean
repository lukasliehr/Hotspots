import HotSpots.Regularity.SmoothHeat.LocalWeightHeatCk

/-! Finite-order extensions have one common closure representative, by
uniqueness of continuous representatives in the original weighted measure. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter
open scoped Topology ContDiff NNReal

namespace HotSpots
open WeightedSobolev ClassicalPDE

theorem positive_cylinder_slice_continuous {d K : ℕ} {F : ℝ × Space d → ℝ}
    (hF : ContDiffOn ℝ K F {p | 0 < p.1}) {t : ℝ} (ht : 0 < t) :
    Continuous (spatialSlice F t) := by
  have hS : IsOpen {p : ℝ × Space d | 0 < p.1} := isOpen_lt continuous_const continuous_fst
  apply continuous_iff_continuousAt.mpr
  intro x
  exact (spatialSlice_contDiffAt ((hF (t, x) ht).contDiffAt (hS.mem_nhds ht))).continuousAt

theorem local_weight_heat_compatible_extensions
    {n : ℕ} {q w : Space (n + 1) → ℝ} {c : ℝ} {O : Set (Space (n + 1))}
    (hq : ContDiff ℝ ∞ q) (hb : Bornology.IsBounded {y | q y < c})
    (hr : ∀ x, q x = c → gradient q x ≠ 0)
    (hO : IsOpen O) (hDO : closure {y | q y < c} ⊆ O)
    (hw : ContDiffOn ℝ ∞ w O) (hp : ∀ x ∈ O, 0 < w x)
    (W : Weight {y | q y < c})
    (hdensity : (fun x => (W.density x : ℝ)) =ᵐ[volume.restrict {y | q y < c}] w)
    (s : CompactSpectrum.OrderedData (Variational.resolvent (WeightedSobolev.scalarMap W)))
    (f : ScalarL2 W) :
    ∃ F : ℝ × Space (n + 1) → ℝ,
      ContDiffOn ℝ 0 F {p | 0 < p.1} ∧
      (∀ t : ℝ≥0, 0 < t →
        Spectral.heat s.basis (Variational.formValue (WeightedSobolev.scalarMap W) s)
          (Variational.formValue_nonneg _ s (scalarMap_norm_le_one W)) t f =ᵐ[W.measure]
            spatialSlice F t) ∧
      ∀ K : ℕ, ∃ G : ℝ × Space (n + 1) → ℝ,
        ContDiffOn ℝ K G {p | 0 < p.1} ∧
          ∀ t : ℝ, 0 < t → EqOn (spatialSlice G t) (spatialSlice F t)
            (closure {y | q y < c}) := by
  obtain ⟨F, hF, hfF⟩ := local_weight_heat_ck_extension hq hb hr hO hDO hw hp W hdensity s 0 f
  refine ⟨F, hF, hfF, ?_⟩
  intro K
  obtain ⟨G, hG, hfG⟩ := local_weight_heat_ck_extension hq hb hr hO hDO hw hp W hdensity s K f
  refine ⟨G, hG, ?_⟩
  intro t ht
  let τ : ℝ≥0 := ⟨t, ht.le⟩
  have hτ : 0 < τ := ht
  apply DomainBasics.continuous_representatives_agree
    (isOpen_lt hq.continuous continuous_const)
    (positive_cylinder_slice_continuous hG ht).continuousOn
    (positive_cylinder_slice_continuous hF ht).continuousOn
  exact W.ae_iff.mp ((hfG τ hτ).symm.trans (hfF τ hτ))

end HotSpots
