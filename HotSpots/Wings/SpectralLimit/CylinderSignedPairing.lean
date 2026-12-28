import HotSpots.Sobolev.Cylinder.CylinderHalfWeights
import HotSpots.Spectrum.Forms.WeightedEigenfunctionBridge

/-! Matching strict signs on both cylinder halves give a positive actual scalar pairing. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.Cylinder
open WeightedSobolev

theorem inner_pos_of_half_signs {n : ℕ} {A : ℝ} {B : Set (Space n)} (hA : 0 < A)
    (W : Weight (slab (-A) A B)) (hW : W.measure ≠ 0) (f g : ScalarL2 W)
    (hfp : ∀ᵐ z ∂volume.restrict (domain A B), 0 < f z)
    (hgp : ∀ᵐ z ∂volume.restrict (domain A B), 0 < g z)
    (hfm : ∀ᵐ z ∂volume.restrict (slab (-A) 0 B), f z < 0)
    (hgm : ∀ᵐ z ∂volume.restrict (slab (-A) 0 B), g z < 0) :
    0 < inner ℝ f g := by
  have hprod : ∀ᵐ z ∂W.measure, 0 < f z * g z := by
    apply (congrArg (fun μ : Measure (Space (n + 1)) => ∀ᵐ z ∂μ, 0 < f z * g z)
      (weighted_half_measure_split hA W)).mpr
    apply ae_add_measure_iff.mpr
    constructor
    · exact (negativeWeight hA W).ae_iff.mpr ((hfm.and hgm).mono fun _ hz => mul_pos_of_neg_of_neg hz.1 hz.2)
    · exact (positiveWeight hA W).ae_iff.mpr ((hfp.and hgp).mono fun _ hz => mul_pos hz.1 hz.2)
  rw [scalar_inner_integral]
  have hnonneg := integral_nonneg_of_ae (hprod.mono fun _ hx => hx.le)
  by_contra h
  have heq := le_antisymm (not_lt.mp h) hnonneg
  have hzero := (integral_eq_zero_iff_of_nonneg_ae (hprod.mono fun _ hx => hx.le)
    ((Lp.memLp f).integrable_mul (Lp.memLp g))).mp heq
  let : NeZero W.measure := ⟨hW⟩
  obtain ⟨z, hp, hz⟩ := (hprod.and hzero).exists
  exact hp.ne' hz

end HotSpots.Cylinder
