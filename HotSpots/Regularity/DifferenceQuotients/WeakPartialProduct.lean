import HotSpots.Regularity.DifferenceQuotients.WeakPartial
import HotSpots.Sobolev.Calculus.BoundedL2Composition

/-! The weak product rule comes from the product of a compact test with
the smooth coefficient. Only the one specified weak derivative is needed. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ContDiff

namespace HotSpots.HasWeakPartial
variable {d : ℕ} {D : Set (Space d)} {f g η : Space d → ℝ} {v : Space d} {C B : ℝ}

theorem smooth_mul (h : HasWeakPartial D v f g) (hη : ContDiff ℝ ∞ η)
    (hb : ∀ᵐ x ∂volume.restrict D, ‖η x‖ ≤ C)
    (hd : ∀ᵐ x ∂volume.restrict D, ‖fderiv ℝ η x v‖ ≤ B) :
    HasWeakPartial D v (fun x => η x * f x)
      (fun x => η x * g x + fderiv ℝ η x v * f x) := by
  have hm := hη.continuous.aestronglyMeasurable (μ := volume.restrict D)
  have hdm : AEStronglyMeasurable (fun x => fderiv ℝ η x v) (volume.restrict D) :=
    ((hη.continuous_fderiv (by simp)).clm_apply continuous_const).aestronglyMeasurable
  have hηf : MemLp (fun x => η x * f x) 2 (volume.restrict D) :=
    L2Composition.bounded_smul_memLp hm h.1 hb
  have hηg : MemLp (fun x => η x * g x) 2 (volume.restrict D) :=
    L2Composition.bounded_smul_memLp hm h.2.1 hb
  have hdf : MemLp (fun x => fderiv ℝ η x v * f x) 2 (volume.restrict D) :=
    L2Composition.bounded_smul_memLp hdm h.1 hd
  refine ⟨hηf, hηg.add hdf, ?_⟩
  intro φ
  have hφ := test_memLp (K := D) φ.smooth φ.compact
  have hdφ := test_fderiv_memLp (K := D) φ.smooth φ.compact v
  have hi₁ : Integrable (fun x => η x * f x * fderiv ℝ φ x v) (volume.restrict D) :=
    hηf.integrable_mul hdφ
  have hi₂ : Integrable (fun x => fderiv ℝ η x v * f x * φ x) (volume.restrict D) :=
    hdf.integrable_mul hφ
  have hi₃ : Integrable (fun x => η x * g x * φ x) (volume.restrict D) :=
    hηg.integrable_mul hφ
  let ψ : Sobolev.Test D := ⟨η * (φ : Space d → ℝ), hη.mul φ.smooth, φ.compact.mul_left,
    tsupport_mul_subset_right.trans φ.supported⟩
  have he := h.2.2 ψ
  have hder (x : Space d) : fderiv ℝ (η * (φ : Space d → ℝ)) x v =
      η x * fderiv ℝ φ x v + φ x * fderiv ℝ η x v := by
    rw [fderiv_mul (hη.differentiable (by simp) x) (φ.smooth.differentiable (by simp) x)]
    rfl
  have hleft : (∫ x in D, f x * fderiv ℝ ψ x v) =
      (∫ x in D, η x * f x * fderiv ℝ φ x v) + ∫ x in D, fderiv ℝ η x v * f x * φ x := by
    rw [← integral_add hi₁ hi₂]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by change f x * fderiv ℝ (η * (φ : Space d → ℝ)) x v = _; rw [hder]; ring
  have hright : (∫ x in D, g x * ψ x) = ∫ x in D, η x * g x * φ x := by
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by change g x * (η x * φ x) = _; ring
  have hsum : (∫ x in D, (η x * g x + fderiv ℝ η x v * f x) * φ x) =
      (∫ x in D, η x * g x * φ x) + ∫ x in D, fderiv ℝ η x v * f x * φ x := by
    simp only [add_mul]
    exact integral_add hi₃ hi₂
  rw [hleft, hright] at he
  rw [hsum]
  linarith

end HotSpots.HasWeakPartial
