import HotSpots.Regularity.Elliptic.BoundaryNormalHigherOrder

/-! Once the tangential first derivatives have the next finite order,
the actual normal-flux formula supplies the missing normal coordinate.
Two weak-order recursions then construct the complete higher Sobolev array. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ContDiff

namespace HotSpots.BoundaryPDE
open Rectangles WeakArray
variable {n m : ℕ} {r R : ℝ}

theorem Coefficients.upgrade_order (A : Coefficients n R) (hA : ContDiff ℝ ∞ A.matrix)
    (hr : 0 < r) (hrR : r < R) (z : Solution A)
    (hf : RawOrder (halfBox n r) m z.f)
    (hu : RawOrder (halfBox n r) (m + 1) z.u)
    (hG : ∀ i, RawOrder (halfBox n r) (m + 1) (z.sourceComponent i))
    (ht : ∀ a, a ≠ Fin.last n → RawOrder (halfBox n r) (m + 1) (z.component a)) :
    RawOrder (halfBox n r) (m + 2) z.u := by
  obtain ⟨K, _, hm⟩ := A.exists_mixedData hr hrR
  obtain ⟨H⟩ := hm z
  have hc (j : Fin (n + 1)) : RawOrder (halfBox n r) m (z.component j) :=
    hu.partial (halfBox_open n r) j (z.first_partial hrR.le j)
  have hH (i j : Fin (n + 1)) (hij : i ≠ Fin.last n ∨ j ≠ Fin.last n) :
      RawOrder (halfBox n r) m (H.entry i j) := by
    rcases hij with hi | hj
    · exact (ht i hi).partial (halfBox_open n r) j
        ((z.first_partial hrR.le i).reverse_mixed (z.first_partial hrR.le j) (H.weak i j (Or.inl hi)))
    · exact (ht j hj).partial (halfBox_open n r) i (H.weak i j (Or.inr hj))
  have hn := H.normalDerivative_order hA hr hrR hf hc hG hH
  have hc' (j : Fin (n + 1)) : RawOrder (halfBox n r) (m + 1) (z.component j) := by
    apply (rawOrder_succ_iff (halfBox_open n r)).mpr
    refine ⟨(hc j).memLp, ?_⟩
    intro i
    by_cases hij : i ≠ Fin.last n ∨ j ≠ Fin.last n
    · exact ⟨H.entry i j, H.weak i j hij, hH i j hij⟩
    · push_neg at hij
      obtain ⟨rfl, rfl⟩ := hij
      exact ⟨H.normalDerivative, H.normalDerivative_weak hr hrR.le, hn⟩
  apply (rawOrder_succ_iff (halfBox_open n r)).mpr
  exact ⟨hu.memLp, fun j => ⟨z.component j, z.first_partial hrR.le j, hc' j⟩⟩

end HotSpots.BoundaryPDE
