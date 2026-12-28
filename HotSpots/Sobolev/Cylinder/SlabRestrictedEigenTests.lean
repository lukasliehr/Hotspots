import HotSpots.Sobolev.Cylinder.SlabZeroExtensionEnergy

/-! A full weak eigenfunction may be tested against every zero-entrance
graph function on a subslab. No condition is imposed on its entrance trace. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.Cylinder

open WeightedSobolev

variable {n : ℕ} {a c b : ℝ} {B : Set (Space n)} (hac : a < c) (hcb : c < b)
  (ho : IsOpen B) (hb : Bornology.IsBounded B) (hc : Convex ℝ B) (hn : B.Nonempty)
  (W : Weight (slab a b B))

variable (V : Weight (slab c b B))
  (hV : V.measure = (rightSlabWeight hac.le W).measure)
include hV
local notation "hsub" => slab_mono (a := c) (b := b) (c := a) (e := b) hac.le le_rfl

theorem restricted_eigenfunction_zero_entrance_tests {μ : ℝ} {F : graph W}
    (hF : IsFormEigenfunction W μ F) (u : graph V)
    (h0 : weightedSlabTrace hcb ho hb hc hn false V u = 0) :
    energy V (restrictTo W V hsub F) u =
      μ * inner ℝ (scalarMap V (restrictTo W V hsub F)) (scalarMap V u) := by
  let v := weightedZeroRightExtension hac hcb ho hb hc hn W V u h0
  calc
    _ = energy W F v := (zeroExtension_energy_pairing hac hcb ho hb hc hn W V hV u h0 F).symm
    _ = μ * inner ℝ (scalarMap W F) (scalarMap W v) :=
      (variational_energy W F v).symm.trans (hF.2 v)
    _ = _ := congrArg (fun x : ℝ => μ * x)
      (zeroExtension_scalar_pairing hac hcb ho hb hc hn W V hV u h0 F)

theorem weak_eigenfunction_restricted_tests {μ : ℝ} {f : Space (n + 1) → ℝ}
    (hf : Weighted.IsEigenfunction W μ f) :
    ∃ F : graph V, scalarMap V F =ᵐ[V.measure] f ∧
      ∀ u : graph V, weightedSlabTrace hcb ho hb hc hn false V u = 0 →
        energy V F u = μ * inner ℝ (scalarMap V F) (scalarMap V u) := by
  obtain ⟨G, hG, hGe⟩ := (WeightedSobolev.isEigenfunction_iff W).mp hf
  refine ⟨restrictTo W V hsub G, (restrictTo_scalar W V hsub G).trans (subset_ae W V hsub hGe), ?_⟩
  intro u h0
  exact restricted_eigenfunction_zero_entrance_tests hac hcb ho hb hc hn W V hV hG u h0

end HotSpots.Cylinder
