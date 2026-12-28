import HotSpots.Regularity.SmoothHeat.SpectralClassicalHeat
import HotSpots.Regularity.SmoothHeat.ClassicalSublevelNeumann
import HotSpots.Regularity.Extension.FiniteDomainCkExtension

/-! Every finite joint regularity order, the actual interior heat equation,
and the actual normal condition for all L2 inputs on positive times. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter Laplacian
open scoped Topology ContDiff NNReal

namespace HotSpots
open WeightedSobolev ClassicalPDE
variable {n : ℕ} {q U : Space (n + 1) → ℝ} {c : ℝ}

theorem spectral_finite_classical_realization
    (hq : ContDiff ℝ ∞ q) (hb : Bornology.IsBounded {y | q y < c})
    (hr : ∀ x, q x = c → gradient q x ≠ 0) (hU : ContDiff ℝ ∞ U)
    (W : Weight {y | q y < c})
    (hdensity : (fun x => (W.density x : ℝ)) =ᵐ[volume.restrict {y | q y < c}]
      (fun x => Real.exp (-U x)))
    (s : CompactSpectrum.OrderedData (Variational.resolvent (WeightedSobolev.scalarMap W)))
    (K : ℕ) (f : ScalarL2 W) :
    ∃ F : ℝ × Space (n + 1) → ℝ,
      ContDiffOn ℝ K F {p | 0 < p.1} ∧
      (∀ t : ℝ, 0 < t → ∀ x, q x < c →
        directional timeDirection F (t, x) = (Δ (spatialSlice F t)) x -
          inner ℝ (gradient U x) (gradient (spatialSlice F t) x)) ∧
      (∀ t : ℝ, 0 < t → ∀ x, q x = c →
        inner ℝ (gradient (spatialSlice F t) x)
          (NormalCoordinates.unitNormal (gradient q x)) = 0) ∧
      (∀ t : ℝ≥0, 0 < t →
        Spectral.heat s.basis (Variational.formValue (WeightedSobolev.scalarMap W) s)
          (Variational.formValue_nonneg _ s (scalarMap_norm_le_one W)) t f =ᵐ[W.measure]
            spatialSlice F t) := by
  let L := max K 2
  let r := n + 1 + L
  have hL : 2 ≤ L := le_max_right _ _
  have hK : K ≤ L := le_max_left _ _
  have hD : IsOpen {y | q y < c} := isOpen_lt hq.continuous continuous_const
  obtain ⟨A⟩ := local_weight_spectral_arrays hq hb hr isOpen_univ (subset_univ _)
    hU.neg.exp.contDiffOn (fun x _ => Real.exp_pos (-U x)) W hdensity s r
  obtain ⟨l, ⟨C⟩⟩ := exists_regular_sublevel_atlas hq hb hr
  obtain ⟨E₀⟩ := C.extensionCover.global_ck_extension hD hb L
  let E := E₀.higherOrder (show n + 1 + L ≤ 2 * r by omega)
  let F := spaceTimeJet A E 0 [] (by simp) f
  have hr1 : 1 ≤ 2 * r := by omega
  refine ⟨F, spaceTimeJet_contDiffOn A E K 0 [] (by simpa using hK) f, ?_, ?_, ?_⟩
  · intro t ht x hx
    exact spaceTimeJet_classical_heat A E hD hb hr1 hL (hU.of_le (by simp)) hdensity 0 ht f x hx
  · intro t ht x hx
    have hv : ContDiff ℝ 2 (spatialSlice F t) := by
      change ContDiff ℝ 2 (E.value (A.heatLimit 0 t f))
      exact (E.regular _).of_le (show (2 : ℕ∞ω) ≤ (L : ℕ∞ω) by exact_mod_cast hL)
    have hgv : ContDiff ℝ 1 (gradient (spatialSlice F t)) :=
      (InnerProductSpace.toDual ℝ (Space (n + 1))).symm.contDiff.comp
        (hv.fderiv_right (by norm_num))
    have hf : Continuous (fun y => -spatialSlice (spaceTimeJet A E 1 [] (by simp) f) t y) := by
      change Continuous (fun y => -E.value (A.heatLimit 1 t f) y)
      simpa only [Pi.neg_apply] using! (E.regular (A.heatLimit 1 t f)).continuous.neg
    have he := spaceTimeJet_neumann A E hD hb hr1 (by omega) hdensity 0 ht f
    exact he.classical_boundary hq (hU.neg.exp.of_le (by simp)) hgv hf hx (hr x hx) (Real.exp_pos _)
  · intro t ht
    apply W.ae_iff.mpr
    have he := spaceTimeJet_represents A E f t ht
    exact (he.trans (W.toBase_ae ℝ _)).symm

end HotSpots
