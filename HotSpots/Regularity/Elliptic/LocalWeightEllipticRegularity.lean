import HotSpots.Regularity.Elliptic.FiniteSpectralRegularity
import HotSpots.Regularity.Elliptic.PositiveSmoothWeightExtension

/-! Finite elliptic regularity with the original hypothesis: the weight
is smooth and positive only on a neighborhood of the domain closure.
Both the Hm-to-H(m+2) bound and the actual finite spectral-power bound follow
from the constructed global extension, without changing the given measure. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ContDiff

namespace HotSpots
open WeightedSobolev
variable {n : ℕ} {q w : Space (n + 1) → ℝ} {c : ℝ} {O : Set (Space (n + 1))}

theorem local_weight_neumann_finite_estimate
    (hq : ContDiff ℝ ∞ q) (hb : Bornology.IsBounded {y | q y < c})
    (hr : ∀ x, q x = c → gradient q x ≠ 0)
    (hO : IsOpen O) (hDO : closure {y | q y < c} ⊆ O)
    (hw : ContDiffOn ℝ ∞ w O) (hp : ∀ x ∈ O, 0 < w x) (m : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (u : Sobolev.graph {y | q y < c}) (F : WeakArray.graph {y | q y < c} m),
      NeumannEquation {y | q y < c} w (Sobolev.gradientMap _ u) (WeakArray.scalarMap _ m F) →
      ∃ U : WeakArray.graph {y | q y < c} (m + 2), WeakArray.scalarMap _ (m + 2) U = Sobolev.scalarMap _ u ∧
        ‖U‖ ≤ M * (‖u‖ + ‖F‖) := by
  obtain ⟨v, hv, hvp, he⟩ := positive_smooth_weight_extension hb.isCompact_closure hO hDO hw hp
  have heq : w =ᵐ[volume.restrict {y | q y < c}] v :=
    (ae_restrict_mem (isOpen_lt hq.continuous continuous_const).measurableSet).mono
      (fun x hx => (he (subset_closure hx)).symm)
  obtain ⟨M, hM, hreg⟩ := regular_sublevel_neumann_finite_estimate hq hb hr hv hvp m
  exact ⟨M, hM, fun u F hu => hreg u F (hu.congr_weight heq)⟩

theorem local_weight_finite_spectral_estimate
    (hq : ContDiff ℝ ∞ q) (hb : Bornology.IsBounded {y | q y < c})
    (hr : ∀ x, q x = c → gradient q x ≠ 0)
    (hO : IsOpen O) (hDO : closure {y | q y < c} ⊆ O)
    (hw : ContDiffOn ℝ ∞ w O) (hp : ∀ x ∈ O, 0 < w x)
    (W : Weight {y | q y < c})
    (hdensity : (fun x => (W.density x : ℝ)) =ᵐ[volume.restrict {y | q y < c}] w)
    (s : CompactSpectrum.OrderedData (Variational.resolvent (WeightedSobolev.scalarMap W))) (r : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (S : Finset ℕ) (a : ℕ → ℝ), ∃ U : WeakArray.graph {y | q y < c} (2 * r),
      WeakArray.scalarMap _ (2 * r) U = W.toBase ℝ (WeightedSobolev.scalarMap W (finitePower W s S a 0)) ∧
      ‖U‖ ≤ M * ∑ j ∈ Finset.range (r + 1), ‖WeightedSobolev.scalarMap W (finitePower W s S a j)‖ := by
  obtain ⟨v, hv, hvp, he⟩ := positive_smooth_weight_extension hb.isCompact_closure hO hDO hw hp
  have heq : w =ᵐ[volume.restrict {y | q y < c}] v :=
    (ae_restrict_mem (isOpen_lt hq.continuous continuous_const).measurableSet).mono
      (fun x hx => (he (subset_closure hx)).symm)
  exact regular_sublevel_finite_spectral_estimate hq hb hr hv hvp W (hdensity.trans heq) s r

end HotSpots
