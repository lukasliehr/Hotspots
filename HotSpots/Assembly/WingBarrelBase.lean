import HotSpots.Barrel.RadialSpectrum.BarrelPolynomialBase
import HotSpots.Wings.Confinement.WingSmoothRayleigh
import HotSpots.Wings.Confinement.WingProbability
import HotSpots.Assembly.WeightedSpectralTransport

/-! Every finite convex wing potential supplies the actual fixed base used by the barrel construction. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open MeasureTheory Set Filter
open scoped NNReal

namespace HotSpots.Wing
open WeightedSobolev
variable {n : ℕ} {c m : ℝ} (hc : 0 ≤ c) (hm : 0 < m)
  (hM : ∀ y : Space n, ‖y‖ ≤ 3 * Real.sqrt n → 4 * excessSum c y ≤ m ^ 2)
  (hn : 0 < n) {E : Space (n + 1) → ℝ} {K : ℝ≥0} (hE : LipschitzWith K E)

theorem exists_barrel_base (hV : ConvexOn ℝ univ E)
    (hpos : ∀ z ∈ neighborhood n m, 0 ≤ E z) {ell : ℝ} (hell : 0 ≤ ell) :
    ∃ B : Barrel.PolynomialBase (domain n m),
      B.potential = potential E c m ell ∧
      B.weight = probabilityWeight hc hm hM hn hE ell ∧
      B.value = firstValue hc hm hM hn hE ell := by
  obtain ⟨L, hL⟩ := potential_lipschitzOn hc hm hM hE ell
  have hcl := closure_domain_subset_neighborhood hn m
  have hcont := hL.continuousOn.mono hcl
  obtain ⟨M, hbound⟩ := ((domain_bounded n m).isCompact_closure.image_of_continuousOn hcont).bddAbove
  let B : Barrel.PolynomialBase (domain n m) :=
    { dimension := Nat.succ_pos n
      domain := ⟨domain_nonempty hn hm, domain_open n m, domain_bounded n m,
        Cylinder.slab_convex (convex_ball 0 _)⟩
      potential := potential E c m ell
      continuous := hcont
      convex := (potential_convex hc hm hM hV hell).subset hcl
        (Cylinder.slab_convex (convex_ball (0 : Space n) (2 * Real.sqrt n))).closure
      M := M
      bounds := fun x hx => ⟨by
        rw [potential_formula]
        exact (hpos x (hcl hx)).trans (le_max_left _ _), hbound ⟨x, hx, rfl⟩⟩
      L := L
      lipschitz := hL.mono (subset_closure.trans hcl) }
  have hw : B.weight = probabilityWeight hc hm hM hn hE ell := rfl
  refine ⟨B, rfl, hw, ?_⟩
  have he : ∀ μ f, Weighted.IsEigenfunction (weight hc hm hM hn hE ell) μ f ↔
      Weighted.IsEigenfunction B.weight μ f := by
    intro μ f
    rw [hw]
    exact (Weighted.isEigenfunction_normalize_iff _ _).symm
  exact (firstValue_transport (weight hc hm hM hn hE ell) B.weight (domain_open n m)
    he (Nat.succ_pos n) (domain_bounded n m) (Cylinder.slab_convex (convex_ball 0 _))
    (domain_nonempty hn hm)).symm

end HotSpots.Wing
