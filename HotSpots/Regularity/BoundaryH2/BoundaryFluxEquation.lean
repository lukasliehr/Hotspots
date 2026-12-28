import HotSpots.Regularity.BoundaryH2.BoundaryMixedPartials
import HotSpots.Regularity.BoundaryH2.BoundaryCoefficientEntries
import HotSpots.Regularity.BoundaryH2.WeakDivergenceIsolation

/-! The actual weak equation gives the compact-test divergence identity
for W=A Du-G on every smaller half box. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.BoundaryPDE
open Rectangles L2Raw
variable {n d : ℕ} {r R : ℝ} {A : Coefficients n R}

theorem integral_supported_subset {D U : Set (Space d)} (hDU : D ⊆ U)
    (f : Space d → ℝ) (hz : ∀ x ∉ D, f x = 0) :
    (∫ x in U, f x) = ∫ x in D, f x := by
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => hz x (fun he => hx (hDU he)))).trans
    (setIntegral_eq_integral_of_forall_compl_eq_zero hz).symm

def Solution.flux (z : Solution A) (x : Space (n + 1)) : Space (n + 1) := A.matrix x (z.Du x) - z.G x

def Solution.fluxComponent (z : Solution A) (i : Fin (n + 1)) (x : Space (n + 1)) : ℝ :=
  inner ℝ (EuclideanSpace.single i 1) (z.flux x)

theorem Solution.principalFlux_memLp (z : Solution A) :
    MemLp (fun x => A.matrix x (z.Du x)) 2 (volume.restrict (halfBox n R)) := by
  apply operator_memLp (A.regular.continuousOn.aestronglyMeasurable (halfBox_open n R).measurableSet) z.weak.2.1
  filter_upwards [ae_restrict_mem (halfBox_open n R).measurableSet] with x hx
  exact A.bounded x hx

theorem Solution.flux_memLp (z : Solution A) : MemLp z.flux 2 (volume.restrict (halfBox n R)) :=
  z.principalFlux_memLp.sub z.vector

theorem Solution.fluxComponent_memLp (z : Solution A) (i : Fin (n + 1)) :
    MemLp (z.fluxComponent i) 2 (volume.restrict (halfBox n R)) :=
  (innerSL ℝ (EuclideanSpace.single i 1)).comp_memLp' z.flux_memLp

theorem Solution.compact_flux_equation (z : Solution A) (hr : 0 < r) (hrR : r ≤ R) (φ : Sobolev.Test (halfBox n r)) :
    (∫ x in halfBox n r, inner ℝ (z.flux x) (gradient φ x)) = ∫ x in halfBox n r, z.f x * φ x := by
  have hR : 0 < R := hr.trans_le hrR
  have hsub : halfBox n r ⊆ halfBox n R := box_subset (halfLower_antitone hrR) (fun _ => hrR)
  have hφ : HasH1Gradient (halfBox n R) φ (gradient φ) := hasH1Gradient_test φ.smooth φ.compact
  have had : Admissible R φ := by
    refine ⟨tsupport φ, φ.compact, ?_, Eventually.of_forall fun x hx => image_eq_zero_of_notMem_tsupport hx⟩
    intro x hx
    have he := hsub (φ.supported hx)
    rw [halfBox_eq_halfSpace_inter hR] at he
    exact he.2
  have heq := z.equation φ (gradient φ) hφ had
  have hzero (x : Space (n + 1)) (hx : x ∉ halfBox n r) : gradient φ x = 0 := by
    simp [gradient, fderiv_of_notMem_tsupport ℝ (fun he => hx (φ.supported he))]
  have hz₁ := integral_supported_subset hsub (fun x => inner ℝ (A.matrix x (z.Du x)) (gradient φ x))
    (fun x hx => by rw [hzero x hx, inner_zero_right])
  have hz₂ := integral_supported_subset hsub (fun x => z.f x * φ x)
    (fun x hx => by rw [image_eq_zero_of_notMem_tsupport (fun he => hx (φ.supported he)), mul_zero])
  have hz₃ := integral_supported_subset hsub (fun x => inner ℝ (z.G x) (gradient φ x))
    (fun x hx => by rw [hzero x hx, inner_zero_right])
  rw [hz₁, hz₂, hz₃] at heq
  have hGp := (hasH1Gradient_test (K := halfBox n r) φ.smooth φ.compact).2.1
  have hi₁ := integrable_inner (z.principalFlux_memLp.mono_measure (Measure.restrict_mono_set volume hsub)) hGp
  have hi₂ := integrable_inner (z.vector.mono_measure (Measure.restrict_mono_set volume hsub)) hGp
  simp only [Solution.flux, inner_sub_left]
  rw [integral_sub hi₁ hi₂]
  linarith

theorem coordinate_gradient_sum (w : Space d) (φ : Space d → ℝ) (x : Space d) :
    (∑ i : Fin d, inner ℝ (EuclideanSpace.single i 1) w * fderiv ℝ φ x (EuclideanSpace.single i 1)) =
      inner ℝ w (gradient φ x) := by
  let e := EuclideanSpace.basisFun (Fin d) ℝ
  calc
    _ = ∑ i, inner ℝ w (inner ℝ (e i) (gradient φ x) • e i) := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [e, EuclideanSpace.basisFun_apply]
      have hd : inner ℝ (EuclideanSpace.single i 1) (gradient φ x) = fderiv ℝ φ x (EuclideanSpace.single i 1) := by
        calc
          _ = inner ℝ (gradient φ x) (EuclideanSpace.single i 1) := real_inner_comm _ _
          _ = _ := inner_gradient_left
      have hw : inner ℝ w (EuclideanSpace.single i 1) = inner ℝ (EuclideanSpace.single i 1) w := real_inner_comm _ _
      rw [real_inner_smul_right, hd, hw]
      ring
    _ = inner ℝ w (∑ i, inner ℝ (e i) (gradient φ x) • e i) := (inner_sum _ _ _).symm
    _ = _ := by rw [e.sum_repr']

theorem Solution.coordinate_flux_equation (z : Solution A) (hr : 0 < r) (hrR : r ≤ R)
    (φ : Sobolev.Test (halfBox n r)) :
    (∑ i, ∫ x in halfBox n r, z.fluxComponent i x * fderiv ℝ φ x (EuclideanSpace.single i 1)) =
      -(∫ x in halfBox n r, (-z.f) x * φ x) := by
  have hsub : halfBox n r ⊆ halfBox n R := box_subset (halfLower_antitone hrR) (fun _ => hrR)
  calc
    _ = ∫ x in halfBox n r, ∑ i, z.fluxComponent i x * fderiv ℝ φ x (EuclideanSpace.single i 1) :=
      (integral_finsetSum Finset.univ (fun i _ =>
        ((z.fluxComponent_memLp i).mono_measure (Measure.restrict_mono_set volume hsub)).integrable_mul
          (test_fderiv_memLp (K := halfBox n r) φ.smooth φ.compact (EuclideanSpace.single i 1)))).symm
    _ = ∫ x in halfBox n r, inner ℝ (z.flux x) (gradient φ x) := by
      apply integral_congr_ae
      exact Eventually.of_forall fun x => coordinate_gradient_sum (z.flux x) φ x
    _ = ∫ x in halfBox n r, z.f x * φ x := z.compact_flux_equation hr hrR φ
    _ = _ := by simp only [Pi.neg_apply, neg_mul, integral_neg, neg_neg]

end HotSpots.BoundaryPDE
