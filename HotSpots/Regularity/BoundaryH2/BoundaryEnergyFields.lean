import HotSpots.Regularity.BoundaryH2.BoundaryDiscreteIdentity
import HotSpots.Regularity.BoundaryH2.HalfSpaceDifferenceBound
import HotSpots.Regularity.BoundaryH2.L2EllipticEnergy

/-! The three literal fields in the cutoff energy expansion. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.BoundaryEnergy
variable {d : ℕ}

def principal (η : SmoothCutoff.Coefficient d) (v : Space d) (h : ℝ)
    (Du : Space d → Space d) (x : Space d) : Space d := η x • WeakDifference.raw v h Du x

def edge (η : SmoothCutoff.Coefficient d) (v : Space d) (h : ℝ)
    (u : Space d → ℝ) (x : Space d) : Space d :=
  (2 * WeakDifference.raw v h u x) • gradient η x

def commutator (η : SmoothCutoff.Coefficient d) (v : Space d) (h : ℝ)
    (A : Space d → Space d →L[ℝ] Space d) (Du : Space d → Space d) (x : Space d) : Space d :=
  η x • (WeakDifference.raw v h A x (Du x))

def testGradient (η : SmoothCutoff.Coefficient d) (v : Space d) (h : ℝ)
    (u : Space d → ℝ) (Du : Space d → Space d) (x : Space d) : Space d :=
  η x • (principal η v h Du x + edge η v h u x)

theorem testGradient_eq (η : SmoothCutoff.Coefficient d) (v : Space d) (h : ℝ)
    (u : Space d → ℝ) (Du : Space d → Space d) (x : Space d) :
    testGradient η v h u Du x = η x ^ 2 • WeakDifference.raw v h Du x +
      (2 * η x * WeakDifference.raw v h u x) • gradient η x := by
  simp only [testGradient, principal, edge]
  module

theorem energy_identity (η : SmoothCutoff.Coefficient d) (v : Space d) (h : ℝ)
    (A : Space d → Space d →L[ℝ] Space d) (u : Space d → ℝ) (Du : Space d → Space d)
    (x : Space d) :
    inner ℝ (WeakDifference.raw v h (fun y => A y (Du y)) x) (testGradient η v h u Du x) =
      inner ℝ (A (x + h • v) (principal η v h Du x) + commutator η v h A Du x)
        (principal η v h Du x + edge η v h u x) := by
  rw [WeakDifference.raw_clm]
  simp only [testGradient, principal, commutator, map_smul, inner_add_left,
    real_inner_smul_left, real_inner_smul_right]

theorem principal_memLp {D : Set (Space d)} (η : SmoothCutoff.Coefficient d)
    (v : Space d) (h : ℝ) {Du : Space d → Space d}
    (hz : MemLp (WeakDifference.raw v h Du) 2 (volume.restrict D)) :
    MemLp (principal η v h Du) 2 (volume.restrict D) := by
  obtain ⟨C, hb⟩ := η.compact.exists_bound_of_continuous η.smooth.continuous
  exact L2Composition.bounded_smul_memLp η.smooth.continuous.aestronglyMeasurable hz
    (Eventually.of_forall hb)

theorem edge_memLp {D : Set (Space d)} (η : SmoothCutoff.Coefficient d)
    (v : Space d) (h : ℝ) {u : Space d → ℝ}
    (hq : MemLp (WeakDifference.raw v h u) 2 (volume.restrict D)) :
    MemLp (edge η v h u) 2 (volume.restrict D) := by
  obtain ⟨C, _, hb⟩ := SmoothCutoff.gradient_bound η
  exact L2VectorMultiplier.memLp (gradient η)
    (continuous_gradient (η.smooth.of_le (by simp))).aestronglyMeasurable
    (Eventually.of_forall hb) (hq.const_smul (2 : ℝ))

theorem edge_size_le {D : Set (Space d)} (η : SmoothCutoff.Coefficient d)
    (v : Space d) (h : ℝ) {u : Space d → ℝ}
    (hq : MemLp (WeakDifference.raw v h u) 2 (volume.restrict D))
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ x, ‖gradient η x‖ ≤ C) :
    L2Raw.size (volume.restrict D) (edge η v h u) ≤
      (2 * C) * L2Raw.size (volume.restrict D) (WeakDifference.raw v h u) := by
  apply L2Raw.size_le_mul hq (edge_memLp η v h hq) (by positivity)
  exact Eventually.of_forall fun x => by
    rw [edge, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have he := mul_le_mul_of_nonneg_left (hb x) (show 0 ≤ 2 * |WeakDifference.raw v h u x| by positivity)
    simpa only [Real.norm_eq_abs, mul_assoc, mul_left_comm, mul_comm] using he

end HotSpots.BoundaryEnergy
