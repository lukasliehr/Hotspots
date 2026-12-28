import HotSpots.Barrel.HeatLift.RegularizedNeumannHeat
import HotSpots.Regularity.BoundaryH2.L2RawPairingLimits

/-! The actual heat weak equation for arbitrary raw representatives and
arbitrary full weak graph tests, ready for integration over fiber parameters. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal

namespace HotSpots.WeightedSobolev
variable {d : ℕ} {D : Set (Space d)} (W : Weight D) (hd : 0 < d)
  (ho : IsOpen D) (hb : Bornology.IsBounded D) (hc : Convex ℝ D) (hn : D.Nonempty)
  {U : Space d → ℝ} {L : ℝ≥0} (hL : LipschitzOnWith L U D) (hUc : ConvexOn ℝ D U)
  (hw : ∀ᵐ x ∂volume.restrict D, (W.density x : ℝ) = Real.exp (-U x))
variable [CompactSpace (closure D)] [IsFiniteMeasure (volume.restrict D)]
local notation "H" => regularizedHeat W hd ho hb hc hn hL hUc hw
local notation "H1" => regularizedHeatFirst W hd ho hb hc hn hL hUc hw

theorem regularizedHeat_weak_raw (lam : ℝ) {eps t : ℝ} (ht : 0 < t + eps)
    (f : ScalarL2 W) {F q : Space d → ℝ} {G Q : Space d → Space d}
    (hF : HasH1Gradient D F G)
    (hrep : F =ᵐ[volume.restrict D] closureExtend (H lam eps t f))
    (hq : HasH1Gradient D q Q) :
    (∫ x, inner ℝ (G x) (Q x) ∂W.measure) =
      ∫ x, (lam * F x - closureExtend (H1 lam eps t f) x) * q x ∂W.measure := by
  obtain ⟨u,hu,hweak⟩ := regularizedHeat_weak W hd ho hb hc hn hL hUc hw lam ht f
  have hrepW : F =ᵐ[W.measure] closureExtend (H lam eps t f) := W.ae_iff.mpr hrep
  have he : u = ofHasH1Gradient W hF := by
    apply scalarMap_injective W ho
    rw [hu]
    apply Lp.ext
    exact (closureInput_ae W ho hb (H lam eps t f)).trans
      (hrepW.symm.trans (scalar_ofHasH1Gradient W hF).symm)
  have hi := hweak (ofHasH1Gradient W hq)
  rw [he,energy_integral,L2.inner_def] at hi
  have hl : (∫ x, inner ℝ (G x) (Q x) ∂W.measure) =
      ∫ x, inner ℝ (gradientMap W (ofHasH1Gradient W hF) x)
        (gradientMap W (ofHasH1Gradient W hq) x) ∂W.measure := by
    apply integral_congr_ae
    filter_upwards [gradient_ofHasH1Gradient W hF,gradient_ofHasH1Gradient W hq] with x hx hy
    rw [hx,hy]
  apply hl.trans (hi.trans ?_)
  apply integral_congr_ae
  filter_upwards [
    Lp.coeFn_sub (lam • closureInput W ho hb (H lam eps t f))
      (closureInput W ho hb (H1 lam eps t f)),
    Lp.coeFn_smul lam (closureInput W ho hb (H lam eps t f)),
    closureInput_ae W ho hb (H lam eps t f),
    closureInput_ae W ho hb (H1 lam eps t f),
    scalar_ofHasH1Gradient W hq,hrepW] with x hsub hsm h0 h1 hqv hFx
  simp only [hsub,Pi.sub_apply,hsm,Pi.smul_apply,smul_eq_mul,h0,h1,hqv,hFx,
    RCLike.inner_apply,conj_trivial,mul_comm]

end HotSpots.WeightedSobolev
