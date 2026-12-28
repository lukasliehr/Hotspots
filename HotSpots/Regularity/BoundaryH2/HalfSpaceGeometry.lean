import HotSpots.Regularity.BoundaryH2.RawWeakDifference
import HotSpots.Regularity.DifferenceQuotients.CoordinateBoxes

/-! Tangential shifts preserve the physical half space. Artificial box faces
are handled solely by smaller radii and compact cutoffs. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.Rectangles
variable {n : ℕ}

def halfSpace (n : ℕ) : Set (Space (n + 1)) := {x | 0 < x (Fin.last n)}

theorem halfSpace_open (n : ℕ) : IsOpen (halfSpace n) :=
  isOpen_Ioi.preimage (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin (n + 1) => ℝ) (Fin.last n)).continuous

theorem halfBox_eq_halfSpace_inter {R : ℝ} (hR : 0 < R) :
    halfBox n R = halfSpace n ∩ fullBox (n + 1) R := by
  ext x
  rw [halfBox_mem]
  constructor
  · intro hx
    refine ⟨hx.2.1, ?_⟩
    intro i
    exact Fin.lastCases ⟨by linarith [hx.2.1], hx.2.2⟩ (fun j => hx.1 j) i
  · intro hx
    exact ⟨fun j => hx.2 j.castSucc, hx.1, (hx.2 (Fin.last n)).2⟩

theorem halfSpace_shift (a : Fin (n + 1)) (ha : a ≠ Fin.last n) (h : ℝ) :
    Translation.domain (h • EuclideanSpace.single a 1) (halfSpace n) = halfSpace n := by
  ext x
  simp [Translation.domain, halfSpace, PiLp.add_apply, PiLp.smul_apply, Pi.single_apply, ha, Ne.symm ha]

theorem fullBox_shift {r R h : ℝ} (hsmall : r + |h| < R) (a : Fin (n + 1)) :
    fullBox (n + 1) r ⊆ Translation.domain (h • EuclideanSpace.single a 1) (fullBox (n + 1) R) := by
  intro x hx i
  change -R < (x + h • EuclideanSpace.single a 1 : Space (n + 1)) i ∧
    (x + h • EuclideanSpace.single a 1 : Space (n + 1)) i < R
  by_cases hi : i = a
  · subst i
    simp only [PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single_apply, ite_self, if_true, smul_eq_mul, mul_one]
    constructor <;> linarith [hx a |>.1, hx a |>.2, le_abs_self h, neg_abs_le h]
  · simp only [PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single_apply, if_neg hi, smul_zero, add_zero]
    constructor <;> linarith [hx i |>.1, hx i |>.2, abs_nonneg h]

theorem halfBox_shift {r R h : ℝ} (hr : 0 < r) (hsmall : r + |h| < R)
    (a : Fin (n + 1)) (ha : a ≠ Fin.last n) :
    halfBox n r ⊆ Translation.domain (h • EuclideanSpace.single a 1) (halfBox n R) := by
  have hR : 0 < R := by linarith [abs_nonneg h]
  rw [halfBox_eq_halfSpace_inter hr, halfBox_eq_halfSpace_inter hR]
  intro x hx
  have hs : x ∈ Translation.domain (h • EuclideanSpace.single a 1) (halfSpace n) := by
    rw [halfSpace_shift a ha h]
    exact hx.1
  exact ⟨hs, fullBox_shift hsmall a hx.2⟩

end HotSpots.Rectangles
