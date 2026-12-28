import HotSpots.Regularity.BoundaryH2.BoundaryFluxDerivatives
import HotSpots.Regularity.BoundaryH2.PositiveC1Reciprocal

/-! Recover the missing pure normal weak derivative from the normal flux.
No classical or weak normal second derivative is assumed. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.BoundaryPDE
open Rectangles
variable {n : ℕ} {r R K : ℝ} {A : Coefficients n R} {z : Solution A}

def Solution.otherNormalFlux (z : Solution A) : Space (n + 1) → ℝ :=
  (∑ j ∈ Finset.univ.erase (Fin.last n), z.term (Fin.last n) j) - z.sourceComponent (Fin.last n)

def MixedData.otherNormalDerivative (H : MixedData z r K) : Space (n + 1) → ℝ :=
  (∑ j ∈ Finset.univ.erase (Fin.last n), H.termDerivative (Fin.last n) j (Fin.last n)) -
    z.sourcePartial (Fin.last n) (Fin.last n)

theorem MixedData.otherNormalDerivative_weak (H : MixedData z r K) (hr : 0 < r) (hrR : r ≤ R) :
    HasWeakPartial (halfBox n r) (EuclideanSpace.single (Fin.last n) 1)
      z.otherNormalFlux H.otherNormalDerivative := by
  have hs := HasWeakPartial.sum (Finset.univ.erase (Fin.last n)) (fun j => z.term (Fin.last n) j)
    (fun j => H.termDerivative (Fin.last n) j (Fin.last n))
    (fun j hj => H.term_weak hr hrR (Fin.last n) j (Fin.last n) (Or.inr (Finset.mem_erase.mp hj).1))
  exact hs.sub (z.sourceComponent_weak hrR (Fin.last n) (Fin.last n))

def MixedData.pureFluxDerivative (H : MixedData z r K) : Space (n + 1) → ℝ :=
  H.normalFluxDerivative - H.otherNormalDerivative

theorem MixedData.pureFluxDerivative_weak (H : MixedData z r K) (hr : 0 < r) (hrR : r ≤ R) :
    HasWeakPartial (halfBox n r) (EuclideanSpace.single (Fin.last n) 1)
      (z.term (Fin.last n) (Fin.last n)) H.pureFluxDerivative := by
  apply ((H.normalFluxDerivative_weak hr hrR).sub (H.otherNormalDerivative_weak hr hrR)).congr ?_ EventuallyEq.rfl
  exact Eventually.of_forall fun x => by
    have he := Finset.add_sum_erase Finset.univ (fun j => z.term (Fin.last n) j x) (Finset.mem_univ (Fin.last n))
    simp only [Pi.sub_apply, Solution.otherNormalFlux, Finset.sum_apply, z.fluxComponent_expand]
    linarith

def Coefficients.normalReciprocal (A : Coefficients n R) (x : Space (n + 1)) : ℝ :=
  (A.entry (Fin.last n) (Fin.last n) x)⁻¹

def MixedData.normalDerivative (H : MixedData z r K) (x : Space (n + 1)) : ℝ :=
  A.normalReciprocal x * H.pureFluxDerivative x +
    fderiv ℝ A.normalReciprocal x (EuclideanSpace.single (Fin.last n) 1) * z.term (Fin.last n) (Fin.last n) x

theorem Coefficients.normalReciprocal_regular (A : Coefficients n R) :
    ContDiffOn ℝ 1 A.normalReciprocal (halfBox n R) :=
  BoundedC1.reciprocal_regular (A.entry_regular (Fin.last n) (Fin.last n)) A.ellipticity_pos
    (fun x hx => A.diagonal_lower (Fin.last n) hx)

theorem Coefficients.normalReciprocal_bound (A : Coefficients n R) {x : Space (n + 1)} (hx : x ∈ halfBox n R) :
    ‖A.normalReciprocal x‖ ≤ A.ellipticity⁻¹ :=
  BoundedC1.reciprocal_bound A.ellipticity_pos (A.diagonal_lower (Fin.last n) hx)

theorem Coefficients.normalReciprocal_gradient_bound (A : Coefficients n R) {x : Space (n + 1)}
    (hx : x ∈ halfBox n R) :
    ‖gradient A.normalReciprocal x‖ ≤ A.ellipticity⁻¹ ^ 2 * A.derivBound :=
  BoundedC1.reciprocal_gradient_bound (halfBox_open n R) (A.entry_regular (Fin.last n) (Fin.last n))
    A.ellipticity_pos hx (A.diagonal_lower (Fin.last n) hx) (A.entry_gradient_bound (Fin.last n) (Fin.last n) hx)

theorem MixedData.normalDerivative_weak (H : MixedData z r K) (hr : 0 < r) (hrR : r ≤ R) :
    HasWeakPartial (halfBox n r) (EuclideanSpace.single (Fin.last n) 1)
      (z.component (Fin.last n)) H.normalDerivative := by
  have hsub : halfBox n r ⊆ halfBox n R := box_subset (halfLower_antitone hrR) (fun _ => hrR)
  have hb : ∀ᵐ x ∂volume.restrict (halfBox n r), ‖A.normalReciprocal x‖ ≤ A.ellipticity⁻¹ := by
    filter_upwards [ae_restrict_mem (halfBox_open n r).measurableSet] with x hx
    exact A.normalReciprocal_bound (hsub hx)
  have hd : ∀ᵐ x ∂volume.restrict (halfBox n r),
      ‖gradient A.normalReciprocal x‖ ≤ A.ellipticity⁻¹ ^ 2 * A.derivBound := by
    filter_upwards [ae_restrict_mem (halfBox_open n r).measurableSet] with x hx
    exact A.normalReciprocal_gradient_bound (hsub hx)
  have hp := (H.pureFluxDerivative_weak hr hrR).c1_mul (halfBox_open n r) (halfBox_bounded n r)
    (halfBox_convex n r) (halfBox_nonempty hr) (A.normalReciprocal_regular.mono hsub) hb hd
  apply hp.congr ?_ EventuallyEq.rfl
  filter_upwards [ae_restrict_mem (halfBox_open n r).measurableSet] with x hx
  have he : A.entry (Fin.last n) (Fin.last n) x ≠ 0 :=
    (A.ellipticity_pos.trans_le (A.diagonal_lower (Fin.last n) (hsub hx))).ne'
  change (A.entry (Fin.last n) (Fin.last n) x)⁻¹ *
    (A.entry (Fin.last n) (Fin.last n) x * z.component (Fin.last n) x) = z.component (Fin.last n) x
  rw [← mul_assoc, inv_mul_cancel₀ he, one_mul]

end HotSpots.BoundaryPDE
