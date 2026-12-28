import HotSpots.Regularity.SmoothHeat.SpectralSpaceTimeSmooth
import HotSpots.Regularity.Extension.FiniteDomainCkExtension

/-! Every finite joint Ck extension of the actual spectral heat is
constructed from the regular sublevel atlas, finite elliptic estimates,
finite spectral tails and the bounded extension operator. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter
open scoped Topology ContDiff NNReal

namespace HotSpots
open WeightedSobolev ClassicalPDE
variable {n : ℕ} {q w : Space (n + 1) → ℝ} {c : ℝ} {O : Set (Space (n + 1))}

theorem local_weight_heat_ck_extension
    (hq : ContDiff ℝ ∞ q) (hb : Bornology.IsBounded {y | q y < c})
    (hr : ∀ x, q x = c → gradient q x ≠ 0)
    (hO : IsOpen O) (hDO : closure {y | q y < c} ⊆ O)
    (hw : ContDiffOn ℝ ∞ w O) (hp : ∀ x ∈ O, 0 < w x)
    (W : Weight {y | q y < c})
    (hdensity : (fun x => (W.density x : ℝ)) =ᵐ[volume.restrict {y | q y < c}] w)
    (s : CompactSpectrum.OrderedData (Variational.resolvent (WeightedSobolev.scalarMap W)))
    (K : ℕ) (f : ScalarL2 W) :
    ∃ F : ℝ × Space (n + 1) → ℝ, ContDiffOn ℝ K F {p | 0 < p.1} ∧
      ∀ t : ℝ≥0, 0 < t →
        Spectral.heat s.basis (Variational.formValue (WeightedSobolev.scalarMap W) s)
          (Variational.formValue_nonneg _ s (scalarMap_norm_le_one W)) t f =ᵐ[W.measure]
            spatialSlice F t := by
  let r := n + 1 + K
  obtain ⟨A⟩ := local_weight_spectral_arrays hq hb hr hO hDO hw hp W hdensity s r
  obtain ⟨l, ⟨C⟩⟩ := exists_regular_sublevel_atlas hq hb hr
  obtain ⟨E₀⟩ := C.extensionCover.global_ck_extension (isOpen_lt hq.continuous continuous_const) hb K
  let E := E₀.higherOrder (show n + 1 + K ≤ 2 * r by omega)
  let F := spaceTimeJet A E 0 [] (by simp) f
  refine ⟨F, spaceTimeJet_contDiffOn A E K 0 [] (by simp) f, ?_⟩
  intro t ht
  apply W.ae_iff.mpr
  have he := spaceTimeJet_represents A E f t ht
  exact (he.trans (W.toBase_ae ℝ _)).symm

end HotSpots
