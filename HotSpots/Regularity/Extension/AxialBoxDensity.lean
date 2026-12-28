import HotSpots.Regularity.Extension.FiniteTranslatedDensity
import HotSpots.Regularity.Extension.HalfBoxFiniteDensity
import HotSpots.Sobolev.Cylinder.CylinderSlab

/-! The positive-shift density construction in first-coordinate slab notation,
used by the explicitly proved flat-interface gluing formulas. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff

namespace HotSpots.Rectangles
variable {n m : ℕ} {r R ε : ℝ}

def axialBox (n : ℕ) (R : ℝ) := Cylinder.slab 0 R (fullBox n R)

theorem axialBox_eq_box (n : ℕ) (R : ℝ) :
    axialBox n R = box (fun i => if i = 0 then 0 else -R) (fun _ => R) := by
  ext x
  change (x 0 ∈ Ioo 0 R ∧ ∀ i : Fin n, x i.succ ∈ Ioo (-R) R) ↔
    ∀ i : Fin (n + 1), x i ∈ Ioo (if i = 0 then 0 else -R) R
  rw [Fin.forall_fin_succ]
  simp

theorem axialBox_open (n : ℕ) (R : ℝ) : IsOpen (axialBox n R) := Cylinder.slab_open (box_open _ _)

theorem axialBox_bounded (n : ℕ) (R : ℝ) : Bornology.IsBounded (axialBox n R) :=
  Cylinder.slab_bounded (box_bounded _ _)

theorem axialBox_subset (hrR : r ≤ R) : axialBox n r ⊆ axialBox n R := by
  rw [axialBox_eq_box, axialBox_eq_box]
  apply box_subset
  · intro i
    split_ifs <;> linarith
  · exact fun _ => hrR

theorem axialBox_normal_buffer (hε : 0 < ε) (hsmall : r + 2 * ε < R)
    {x : Space (n + 1)} (hx : x ∈ closure (axialBox n r)) :
    closedBall x (ε / 2) ⊆ Translation.domain (ε • EuclideanSpace.single 0 1) (axialBox n R) := by
  rw [axialBox_eq_box] at hx
  intro y hy
  change y + ε • EuclideanSpace.single 0 1 ∈ axialBox n R
  rw [axialBox_eq_box]
  intro i
  have hxi := closure_box_coordinate (fun i : Fin (n + 1) => if i = 0 then 0 else -r) (fun _ => r) hx i
  have hdist : |y i - x i| ≤ ε / 2 := by
    exact (show |y i - x i| ≤ dist y x by simpa only [Real.dist_eq] using PiLp.dist_apply_le y x i).trans hy
  have habs := abs_le.mp hdist
  by_cases hi : i = 0
  · subst i
    simp only [ite_true] at hxi ⊢
    have he : (y + ε • EuclideanSpace.single 0 1 : Space (n + 1)) 0 = y 0 + ε := by simp
    rw [he]
    exact ⟨by linarith [hxi.1], by linarith [hxi.2]⟩
  · simp only [if_neg hi] at hxi ⊢
    have he : (y + ε • EuclideanSpace.single 0 1 : Space (n + 1)) i = y i := by simp [hi]
    rw [he]
    exact ⟨by linarith [hxi.1], by linarith [hxi.2]⟩

theorem axialBox_finite_density (hrR : r < R) (u : WeakArray.graph (axialBox n R) m) :
    WeakArray.restrict (axialBox_subset hrR.le) u ∈ closure (WeakArray.smoothPairs (axialBox n r) m) := by
  let a : ℕ → Space (n + 1) := fun j => normalParameter r R j • EuclideanSpace.single 0 1
  have ha : Tendsto a atTop (𝓝 0) := by
    simpa only [zero_smul] using (normalParameter_tendsto r R).smul_const
      (EuclideanSpace.single 0 1 : Space (n + 1))
  apply WeakArray.translated_density (axialBox_open n R) (axialBox_bounded n R)
    (axialBox_open n r).measurableSet (axialBox_subset hrR.le) ha (fun j => normalParameter r R j / 2)
    (fun j => half_pos (normalParameter_bounds hrR j).1) ?_ u
  intro j x hx
  exact axialBox_normal_buffer (normalParameter_bounds hrR j).1 (normalParameter_bounds hrR j).2
    (subset_closure hx)

end HotSpots.Rectangles
