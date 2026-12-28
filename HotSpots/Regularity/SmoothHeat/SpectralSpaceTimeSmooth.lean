import HotSpots.Regularity.SmoothHeat.SpectralSpaceTimeLimit

/-! Every finite joint order follows by induction from the actual time and
space coordinate derivatives of the uniform limit. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter
open scoped Topology ContDiff NNReal

namespace HotSpots.WeightedSobolev
open Spectral ClassicalPDE
variable {d r K : ℕ} {D : Set (Space d)} {W : Weight D}
  {s : CompactSpectrum.OrderedData (Variational.resolvent (scalarMap W))}
  (A : SpectralArrayData W s r) (E : WeakArray.CkExtensionData D D K (2 * r))

theorem spaceTimeJet_contDiffOn (j k : ℕ) (w : List (Fin d)) (hw : w.length + j ≤ K)
    (f : ScalarL2 W) :
    ContDiffOn ℝ j (spaceTimeJet A E k w (by omega) f) {p | 0 < p.1} := by
  have hS : IsOpen {p : ℝ × Space d | 0 < p.1} := isOpen_lt continuous_const continuous_fst
  induction j generalizing k w with
  | zero =>
    apply contDiffOn_zero.mpr
    intro p hp
    exact (spaceTimeJet_continuousAt A E k w (by omega) f hp).continuousWithinAt
  | succ j ih =>
    have hw1 : w.length + 1 ≤ K := by omega
    change ContDiffOn ℝ ((j : ℕ∞ω) + 1) _ _
    apply (contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn hS.uniqueDiffOn).mpr
    refine ⟨by simp, fun p => jetAssemble d (fun i => nextSpaceTimeJet A E k w hw1 f i p), ?_, ?_⟩
    · apply (jetAssemble d).contDiff.comp_contDiffOn
      apply contDiffOn_pi.mpr
      intro i
      cases i with
      | none => exact ih (k + 1) w (by omega)
      | some i => exact ih k (w ++ [i]) (by simp only [List.length_append, List.length_singleton]; omega)
    · intro p hp
      exact (spaceTimeJet_hasFDerivAt A E k w hw1 f hp).hasFDerivWithinAt

theorem spaceTimeJet_represents (f : ScalarL2 W) (t : ℝ≥0) (ht : 0 < t) :
    (fun x => spaceTimeJet A E 0 [] (by simp) f (t, x)) =ᵐ[volume.restrict D]
      W.toBase ℝ (Spectral.heat s.basis (Variational.formValue (scalarMap W) s)
        (Variational.formValue_nonneg _ s (scalarMap_norm_le_one W)) t f) := by
  have h := E.agreement (A.heatLimit 0 t f)
  rw [A.heatLimit_scalar t ht f] at h
  exact h

end HotSpots.WeightedSobolev
