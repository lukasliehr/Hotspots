import HotSpots.Heat.Gradient.ActualNeumannTwoPoint

/-! A dependent-type transport wrapper for applying the regular-sublevel
two-point theorem to a domain presented by a proved set equality. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ContDiff NNReal

namespace HotSpots.WeightedSobolev

open ClassicalPDE

variable {n : ℕ} {D : Set (Space (n + 1))}
  {q U : Space (n + 1) → ℝ} {c ρ : ℝ}

theorem actual_neumann_twoPoint_contraction_of_domain_eq
    (hD : D = {x | q x < c})
    (hq : ContDiff ℝ ∞ q) (hqc : ConvexOn ℝ univ q)
    (hoD : IsOpen D) (hbD : Bornology.IsBounded D) (hcD : Convex ℝ D) (hnD : D.Nonempty)
    (hg : ∀ x, q x = c → gradient q x ≠ 0)
    {O : Set (Space (n + 1))} (hO : IsOpen O) (hDO : closure D ⊆ O)
    (hU : ContDiffOn ℝ ∞ U O)
    (W : Weight D)
    (hdensity : (fun x => (W.density x : ℝ)) =ᵐ[volume.restrict D]
      (fun x => Real.exp (-U x)))
    (hρ : 0 ≤ ρ)
    (hmono : ∀ x y, x ∈ D → y ∈ D →
      ρ * ‖x - y‖ ^ 2 ≤ inner ℝ (gradient U x - gradient U y) (x - y))
    {L : ℝ≥0} (f : C(closure D, ℝ)) (hf : LipschitzWith L f)
    (t : ℝ≥0) :
    letI : CompactSpace (closure D) :=
      isCompact_iff_compactSpace.mp hbD.isCompact_closure
    letI : IsFiniteMeasure (volume.restrict D) :=
      ⟨by simpa using hbD.measure_lt_top (μ := volume)⟩
    ∃ F : C(closure D, ℝ),
      closureInput W hoD hbD F =
        neumannHeat W (by omega) hoD hbD hcD hnD t (closureInput W hoD hbD f) ∧
      LipschitzWith
        ⟨decayingSlope ρ (L : ℝ) t, decayingSlope_nonneg L.coe_nonneg⟩ F := by
  subst D
  exact actual_neumann_twoPoint_contraction hq hqc hbD hnD hg hO hDO hU W
    hdensity hρ hmono f hf t

end HotSpots.WeightedSobolev
