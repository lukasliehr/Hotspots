import HotSpots.Regularity.Elliptic.BoundarySmoothCoefficients
import HotSpots.Regularity.Elliptic.RawWeakOrderAlgebra

/-! The recovered normal second derivative has every finite Sobolev order
supplied by the source and the already constructed mixed derivatives.
All higher product derivatives come from actual finite weak arrays. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ContDiff

namespace HotSpots.BoundaryPDE
open Rectangles WeakArray
variable {n m : ℕ} {r R K : ℝ} {A : Coefficients n R} {z : Solution A}

theorem MixedData.termDerivative_order (H : MixedData z r K) (hA : ContDiff ℝ ∞ A.matrix)
    (i j k : Fin (n + 1)) (hH : RawOrder (halfBox n r) m (H.entry k j))
    (hu : RawOrder (halfBox n r) m (z.component j)) : RawOrder (halfBox n r) m (H.termDerivative i j k) := by
  have h₁ := hH.smooth_mul (halfBox_open n r) (halfBox_bounded n r) (A.entry_smooth hA i j)
  have h₂ := hu.smooth_mul (halfBox_open n r) (halfBox_bounded n r)
    (A.entry_direction_smooth hA i j (EuclideanSpace.single k 1))
  exact h₁.add h₂

theorem MixedData.normalDerivative_order (H : MixedData z r K) (hA : ContDiff ℝ ∞ A.matrix)
    (hr : 0 < r) (hrR : r < R)
    (hf : RawOrder (halfBox n r) m z.f)
    (hu : ∀ j, RawOrder (halfBox n r) m (z.component j))
    (hG : ∀ i, RawOrder (halfBox n r) (m + 1) (z.sourceComponent i))
    (hH : ∀ i j, (i ≠ Fin.last n ∨ j ≠ Fin.last n) → RawOrder (halfBox n r) m (H.entry i j)) :
    RawOrder (halfBox n r) m H.normalDerivative := by
  have hs (i k : Fin (n + 1)) : RawOrder (halfBox n r) m (z.sourcePartial i k) :=
    (hG i).partial (halfBox_open n r) k (z.sourceComponent_weak hrR.le i k)
  have hflux (i : Fin (n + 1)) (hi : i ≠ Fin.last n) : RawOrder (halfBox n r) m (H.fluxDerivative i) := by
    have he := RawOrder.sum Finset.univ (fun j => H.termDerivative i j i)
      (fun j _ => H.termDerivative_order hA i j i (hH i j (Or.inl hi)) (hu j))
    exact he.sub (hs i i)
  have hnormal : RawOrder (halfBox n r) m H.normalFluxDerivative := by
    exact hf.neg.sub (RawOrder.sum (Finset.univ.erase (Fin.last n)) H.fluxDerivative
      (fun i hi => hflux i (Finset.mem_erase.mp hi).1))
  have hother : RawOrder (halfBox n r) m H.otherNormalDerivative := by
    have he := RawOrder.sum (Finset.univ.erase (Fin.last n))
      (fun j => H.termDerivative (Fin.last n) j (Fin.last n))
      (fun j hj => H.termDerivative_order hA (Fin.last n) j (Fin.last n)
        (hH (Fin.last n) j (Or.inr (Finset.mem_erase.mp hj).1)) (hu j))
    exact he.sub (hs (Fin.last n) (Fin.last n))
  have hpure : RawOrder (halfBox n r) m H.pureFluxDerivative := hnormal.sub hother
  have hterm : RawOrder (halfBox n r) m (z.term (Fin.last n) (Fin.last n)) :=
    (hu (Fin.last n)).smooth_mul (halfBox_open n r) (halfBox_bounded n r)
      (A.entry_smooth hA (Fin.last n) (Fin.last n))
  obtain ⟨ρ, hρ, he⟩ := A.normalReciprocal_extension hA hr hrR
  have h₁ := hpure.smooth_mul (halfBox_open n r) (halfBox_bounded n r) hρ
  have h₂ := hterm.smooth_mul (halfBox_open n r) (halfBox_bounded n r)
    ((hρ.fderiv_right (by simp)).clm_apply (contDiff_const (c := EuclideanSpace.single (Fin.last n) (1 : ℝ))))
  apply (h₁.add h₂).congr
  filter_upwards [ae_restrict_mem (halfBox_open n r).measurableSet] with x hx
  change ρ x * H.pureFluxDerivative x +
    fderiv ℝ ρ x (EuclideanSpace.single (Fin.last n) 1) * z.term (Fin.last n) (Fin.last n) x = H.normalDerivative x
  rw [(he x hx).1, (he x hx).2]
  rfl

end HotSpots.BoundaryPDE
