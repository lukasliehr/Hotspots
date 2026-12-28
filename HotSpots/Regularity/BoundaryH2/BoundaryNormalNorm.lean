import HotSpots.Regularity.BoundaryH2.BoundaryNormalRecovery

/-! The recovered pure normal derivative satisfies an explicit L2 estimate. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.BoundaryPDE
open Rectangles L2Raw BoundaryEnergy
variable {n : ℕ} {r R K : ℝ} {A : Coefficients n R} {z : Solution A}

theorem normal_erase_card : (Finset.univ.erase (Fin.last n)).card = n := by
  simp

theorem MixedData.normalFluxDerivative_size_le (H : MixedData z r K) (hr : 0 < r) (hrR : r ≤ R) :
    size (volume.restrict (halfBox n r)) H.normalFluxDerivative ≤
      (1 + n * A.fluxConstant K) * z.sourceSize := by
  have hm := fun i (hi : i ∈ Finset.univ.erase (Fin.last n)) =>
    (H.fluxDerivative_weak hr hrR i (Finset.mem_erase.mp hi).1).2.1
  have hs := size_sum_le_card (Finset.univ.erase (Fin.last n)) H.fluxDerivative hm
    (fun i hi => H.fluxDerivative_size_le hr hrR i (Finset.mem_erase.mp hi).1)
  rw [normal_erase_card] at hs
  have hf : MemLp z.f 2 (volume.restrict (halfBox n r)) := z.source.mono_measure (Measure.restrict_mono_set volume
    (box_subset (halfLower_antitone hrR) (fun _ => hrR)))
  have ht := size_sub_le hf.neg (memLp_sum _ H.fluxDerivative hm)
  rw [size_neg hf] at ht
  change size (volume.restrict (halfBox n r)) H.normalFluxDerivative ≤ _ at ht
  have hb := z.scalarSource_size_le hrR
  nlinarith only [hs, ht, hb]

theorem MixedData.otherNormalDerivative_size_le (H : MixedData z r K) (hr : 0 < r) (hrR : r ≤ R) :
    size (volume.restrict (halfBox n r)) H.otherNormalDerivative ≤
      (n * (A.bound * K + A.derivBound) + 1) * z.sourceSize := by
  have hm := fun j (hj : j ∈ Finset.univ.erase (Fin.last n)) =>
    (H.term_weak hr hrR (Fin.last n) j (Fin.last n) (Or.inr (Finset.mem_erase.mp hj).1)).2.1
  have hs := size_sum_le_card (Finset.univ.erase (Fin.last n))
    (fun j => H.termDerivative (Fin.last n) j (Fin.last n)) hm
    (fun j _ => H.termDerivative_size_le hrR (Fin.last n) j (Fin.last n))
  rw [normal_erase_card] at hs
  have ht := size_sub_le (memLp_sum _ _ hm) (z.sourceComponent_weak hrR (Fin.last n) (Fin.last n)).2.1
  change size (volume.restrict (halfBox n r)) H.otherNormalDerivative ≤ _ at ht
  have hb := z.sourcePartial_size_le hrR (Fin.last n) (Fin.last n)
  nlinarith only [hs, ht, hb]

def Coefficients.pureFluxConstant (A : Coefficients n R) (K : ℝ) : ℝ :=
  2 + n * A.fluxConstant K + n * (A.bound * K + A.derivBound)

theorem MixedData.pureFluxDerivative_size_le (H : MixedData z r K) (hr : 0 < r) (hrR : r ≤ R) :
    size (volume.restrict (halfBox n r)) H.pureFluxDerivative ≤ A.pureFluxConstant K * z.sourceSize := by
  have ht := size_sub_le (H.normalFluxDerivative_weak hr hrR).2.1 (H.otherNormalDerivative_weak hr hrR).2.1
  change size (volume.restrict (halfBox n r)) H.pureFluxDerivative ≤ _ at ht
  have h₁ := H.normalFluxDerivative_size_le hr hrR
  have h₂ := H.otherNormalDerivative_size_le hr hrR
  unfold Coefficients.pureFluxConstant
  nlinarith only [ht, h₁, h₂]

theorem Solution.term_size_le (z : Solution A) (hrR : r ≤ R) (i j : Fin (n + 1)) :
    size (volume.restrict (halfBox n r)) (z.term i j) ≤ A.bound * z.sourceSize := by
  have hsub : halfBox n r ⊆ halfBox n R := box_subset (halfLower_antitone hrR) (fun _ => hrR)
  have hb : ∀ᵐ x ∂volume.restrict (halfBox n r), ‖A.entry i j x‖ ≤ A.bound := by
    filter_upwards [ae_restrict_mem (halfBox_open n r).measurableSet] with x hx
    exact A.entry_bound i j (hsub hx)
  have hs := smul_size_le (((A.entry_regular i j).mono hsub).continuousOn.aestronglyMeasurable
    (μ := volume) (halfBox_open n r).measurableSet) (z.first_partial hrR j).2.1 A.bound_nonneg hb
  change size (volume.restrict (halfBox n r)) (z.term i j) ≤ _ at hs
  exact hs.trans (mul_le_mul_of_nonneg_left (z.component_size_le hrR j) A.bound_nonneg)

def Coefficients.normalConstant (A : Coefficients n R) (K : ℝ) : ℝ :=
  A.ellipticity⁻¹ * A.pureFluxConstant K + (A.ellipticity⁻¹ ^ 2 * A.derivBound) * A.bound

theorem Coefficients.normalConstant_nonneg (A : Coefficients n R) (hK : 0 ≤ K) :
    0 ≤ A.normalConstant K := by
  unfold normalConstant pureFluxConstant fluxConstant
  positivity [A.bound_nonneg, A.derivBound_nonneg, A.ellipticity_pos]

theorem MixedData.normalDerivative_size_le (H : MixedData z r K) (hr : 0 < r) (hrR : r ≤ R) :
    size (volume.restrict (halfBox n r)) H.normalDerivative ≤ A.normalConstant K * z.sourceSize := by
  have hsub : halfBox n r ⊆ halfBox n R := box_subset (halfLower_antitone hrR) (fun _ => hrR)
  have hb : ∀ᵐ x ∂volume.restrict (halfBox n r), ‖A.normalReciprocal x‖ ≤ A.ellipticity⁻¹ := by
    filter_upwards [ae_restrict_mem (halfBox_open n r).measurableSet] with x hx
    exact A.normalReciprocal_bound (hsub hx)
  have hd : ∀ᵐ x ∂volume.restrict (halfBox n r),
      ‖gradient A.normalReciprocal x‖ ≤ A.ellipticity⁻¹ ^ 2 * A.derivBound := by
    filter_upwards [ae_restrict_mem (halfBox_open n r).measurableSet] with x hx
    exact A.normalReciprocal_gradient_bound (hsub hx)
  have hp := H.pureFluxDerivative_weak hr hrR
  have hi := inv_nonneg.mpr A.ellipticity_pos.le
  have hg := mul_nonneg (sq_nonneg A.ellipticity⁻¹) A.derivBound_nonneg
  have ht := HasWeakPartial.c1_derivative_size_le (halfBox_open n r) (A.normalReciprocal_regular.mono hsub)
    hi hg hb hd hp.1 hp.2.1 (EuclideanSpace.single (Fin.last n) 1)
  simp only [coordinate_norm_one, mul_one] at ht
  change size (volume.restrict (halfBox n r)) H.normalDerivative ≤ _ at ht
  have h₁ := mul_le_mul_of_nonneg_left (H.pureFluxDerivative_size_le hr hrR) hi
  have h₂ := mul_le_mul_of_nonneg_left (z.term_size_le hrR (Fin.last n) (Fin.last n)) hg
  unfold Coefficients.normalConstant
  nlinarith only [ht, h₁, h₂]

end HotSpots.BoundaryPDE
