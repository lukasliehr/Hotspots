import HotSpots.Foundations.CylinderOddHeat
import HotSpots.Foundations.ActualNeumannGradient

/-! Sharp closure Lipschitz regularization of mixed heat by odd reflection. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped Topology NNReal
namespace HotSpots.Cylinder
open WeightedSobolev
variable {n : ℕ} {A : ℝ} {B : Set (Space n)} (hA : 0 < A) (ho : IsOpen B)
  (hb : Bornology.IsBounded B) (hc : Convex ℝ B) (hn : B.Nonempty)
  (W : Weight (slab (-A) A B))
  (hsym : (fun z => W.density (reflection n z)) =ᵐ[volume.restrict (slab (-A) A B)] W.density)

include hsym in
theorem mixedHeat_closure_lipschitz
    {U : Space (n + 1) → ℝ} {L : ℝ≥0}
    (hL : LipschitzOnWith L U (slab (-A) A B)) (hUc : ConvexOn ℝ (slab (-A) A B) U)
    (hw : ∀ᵐ x ∂volume.restrict (slab (-A) A B), (W.density x : ℝ) = Real.exp (-U x))
    (t : ℝ≥0) (ht : 0 < t) (f : ScalarL2 (positiveWeight hA W))
    {M : ℝ} (hM : 0 ≤ M) (hf : ∀ᵐ x ∂(positiveWeight hA W).measure, ‖f x‖ ≤ M) :
    ClosureLipschitz (positiveWeight hA W)
      ⟨M / Real.sqrt (2 * (t : ℝ)), by positivity⟩ M
      (mixedHeat hA ho hb hc hn (positiveWeight hA W) t f) := by
  have he := oddL2Extension_norm_bound hA ho W hsym f hf
  obtain ⟨F, hF, hFb, hFe⟩ := convex_potential_heat_lipschitz W (Nat.succ_pos n)
    (slab_open ho) (slab_bounded hb) (slab_convex hc) (slab_nonempty (by linarith) hn)
    (smoothHeatPremise (n + 1) (Nat.succ_pos n)) hL hUc hw t ht
    (oddL2Extension hA ho W hsym f) hM he
  have hs : closure (domain A B) ⊆ closure (slab (-A) A B) :=
    closure_mono (slab_mono (a := 0) (b := A) (c := -A) (e := A) (by linarith) le_rfl)
  refine ⟨F, hF.mono hs, fun x hx => hFb x (hs hx), ?_⟩
  have hh := (positiveWeight_ac hA ho W).ae_eq hFe
  rw [← mixedHeat_odd_extension hA ho hb hc hn W hsym t f] at hh
  exact (oddL2Extension_right hA ho W hsym _).symm.trans hh

end HotSpots.Cylinder
