import HotSpots.Regularity.BoundaryH2.BoundaryFluxProducts

/-! Tangential derivatives of the actual flux, and the normal flux
derivative supplied by the original compact-test divergence equation. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.BoundaryPDE
open Rectangles L2Raw
variable {n : ℕ} {r R K : ℝ} {A : Coefficients n R} {z : Solution A}

def MixedData.fluxDerivative (H : MixedData z r K) (i : Fin (n + 1)) : Space (n + 1) → ℝ :=
  (∑ j, H.termDerivative i j i) - z.sourcePartial i i

def Coefficients.fluxConstant (A : Coefficients n R) (K : ℝ) : ℝ :=
  (n + 1 : ℕ) * (A.bound * K + A.derivBound) + 1

theorem MixedData.fluxDerivative_weak (H : MixedData z r K) (hr : 0 < r) (hrR : r ≤ R)
    (i : Fin (n + 1)) (hi : i ≠ Fin.last n) :
    HasWeakPartial (halfBox n r) (EuclideanSpace.single i 1) (z.fluxComponent i) (H.fluxDerivative i) := by
  have hs := HasWeakPartial.sum Finset.univ (fun j => z.term i j) (fun j => H.termDerivative i j i)
    (fun j _ => H.term_weak hr hrR i j i (Or.inl hi))
  apply (hs.sub (z.sourceComponent_weak hrR i i)).congr ?_ EventuallyEq.rfl
  exact Eventually.of_forall fun x => by
    simp only [Pi.sub_apply, Finset.sum_apply]
    exact (z.fluxComponent_expand i x).symm

theorem MixedData.fluxDerivative_size_le (H : MixedData z r K) (hr : 0 < r) (hrR : r ≤ R)
    (i : Fin (n + 1)) (hi : i ≠ Fin.last n) :
    size (volume.restrict (halfBox n r)) (H.fluxDerivative i) ≤ A.fluxConstant K * z.sourceSize := by
  have hm : ∀ j ∈ Finset.univ, MemLp (H.termDerivative i j i) 2 (volume.restrict (halfBox n r)) :=
    fun j _ => (H.term_weak hr hrR i j i (Or.inl hi)).2.1
  have hs := size_sum_le Finset.univ (fun j => H.termDerivative i j i) hm
  have hb := Finset.sum_le_sum (s := Finset.univ) (fun j _ => H.termDerivative_size_le hrR i j i)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hb
  have hg := z.sourcePartial_size_le hrR i i
  have ht := size_sub_le (memLp_sum Finset.univ (fun j => H.termDerivative i j i) hm)
    (z.sourceComponent_weak hrR i i).2.1
  change size (volume.restrict (halfBox n r)) (H.fluxDerivative i) ≤ _ at ht
  unfold Coefficients.fluxConstant
  nlinarith only [hs, hb, hg, ht]

def MixedData.normalFluxDerivative (H : MixedData z r K) : Space (n + 1) → ℝ :=
  -z.f - ∑ i ∈ Finset.univ.erase (Fin.last n), H.fluxDerivative i

theorem MixedData.normalFluxDerivative_weak (H : MixedData z r K) (hr : 0 < r) (hrR : r ≤ R) :
    HasWeakPartial (halfBox n r) (EuclideanSpace.single (Fin.last n) 1)
      (z.fluxComponent (Fin.last n)) H.normalFluxDerivative := by
  have hsub : halfBox n r ⊆ halfBox n R := box_subset (halfLower_antitone hrR) (fun _ => hrR)
  exact WeakDivergence.isolate (Fin.last n) z.fluxComponent H.fluxDerivative (-z.f)
    (fun i => (z.fluxComponent_memLp i).mono_measure (Measure.restrict_mono_set volume hsub))
    ((z.source.mono_measure (Measure.restrict_mono_set volume hsub)).neg)
    (fun i hi => H.fluxDerivative_weak hr hrR i hi) (z.coordinate_flux_equation hr hrR)

end HotSpots.BoundaryPDE
