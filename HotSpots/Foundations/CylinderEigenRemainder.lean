import HotSpots.Foundations.CylinderMixedSpace
import HotSpots.Foundations.HilbertRemainderEnergy

/-! An eigenfunction remainder identity in the actual weighted gradient energy. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open Set
namespace HotSpots.Cylinder
open WeightedSobolev
variable {n : ℕ} {A : ℝ} {B : Set (Space n)} (hA : 0 < A) (ho : IsOpen B)
  (hb : Bornology.IsBounded B) (hc : Convex ℝ B) (hn : B.Nonempty) (W : Weight (domain A B))

theorem mixed_eigen_remainder_energy {ev : ℝ} (g u : mixedSpace hA ho hb hc hn W) (c : ℝ)
    (hg : ∀ v : mixedSpace hA ho hb hc hn W,
      energy W g.val v.val = ev * inner ℝ (scalarMap W g.val) (scalarMap W v.val)) :
    energy W (u - c • g).val (u - c • g).val = energy W u.val u.val - ev * ‖scalarMap W u.val‖ ^ 2 +
      ev * ‖scalarMap W u.val - c • scalarMap W g.val‖ ^ 2 := by
  have hG : gradientMap W (u - c • g).val = gradientMap W u.val - c • gradientMap W g.val := by
    simp only [Submodule.coe_sub, Submodule.coe_smul, map_sub, map_smul]
  change inner ℝ (gradientMap W (u - c • g).val) (gradientMap W (u - c • g).val) = _
  rw [hG]
  exact hilbert_remainder_energy (scalarMap W u.val) (scalarMap W g.val)
    (gradientMap W u.val) (gradientMap W g.val) c ev (hg g) (hg u)

end HotSpots.Cylinder
