import HotSpots.Regularity.BoundaryH2.WeakPartialH1MultiplierTest

/-! The bounded C1 product rule for one actual weak derivative. The other
weak derivatives of the differentiated function are never assumed. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.HasWeakPartial
variable {d : ℕ} {D : Set (Space d)} {v : Space d} {f g η : Space d → ℝ} {C B : ℝ}

theorem c1_mul (h : HasWeakPartial D v f g)
    (ho : IsOpen D) (hD : Bornology.IsBounded D) (hc : Convex ℝ D) (hn : D.Nonempty)
    (hη : ContDiffOn ℝ 1 η D) (hb : ∀ᵐ x ∂volume.restrict D, ‖η x‖ ≤ C)
    (hd : ∀ᵐ x ∂volume.restrict D, ‖gradient η x‖ ≤ B) :
    HasWeakPartial D v (fun x => η x * f x)
      (fun x => η x * g x + fderiv ℝ η x v * f x) := by
  let : IsFiniteMeasure (volume.restrict D) := ⟨by simpa using hD.measure_lt_top (μ := volume)⟩
  have hm := hη.continuousOn.aestronglyMeasurable (μ := volume) ho.measurableSet
  have hgm := gradient_aestronglyMeasurable_of_contDiffOn ho hη
  have hη₂ : MemLp η 2 (volume.restrict D) := MemLp.of_bound hm C hb
  have hg₂ : MemLp (gradient η) 2 (volume.restrict D) := MemLp.of_bound hgm B hd
  have hw := hasH1Gradient_of_differentiableOn ho (hη.differentiableOn (by norm_num)) hη₂ hg₂
  have hdm : AEStronglyMeasurable (fun x => fderiv ℝ η x v) (volume.restrict D) := by
    have hi : AEStronglyMeasurable (fun x => inner ℝ (gradient η x) v) (volume.restrict D) :=
      hgm.inner aestronglyMeasurable_const
    simpa only [inner_gradient_left] using hi
  have hdb : ∀ᵐ x ∂volume.restrict D, ‖fderiv ℝ η x v‖ ≤ B * ‖v‖ := by
    filter_upwards [hd] with x hx
    rw [← inner_gradient_left]
    exact (norm_inner_le_norm (𝕜 := ℝ) (gradient η x) v).trans
      (mul_le_mul_of_nonneg_right hx (norm_nonneg v))
  have hηf : MemLp (fun x => η x * f x) 2 (volume.restrict D) := L2Composition.bounded_smul_memLp hm h.1 hb
  have hηg : MemLp (fun x => η x * g x) 2 (volume.restrict D) := L2Composition.bounded_smul_memLp hm h.2.1 hb
  have hdf : MemLp (fun x => fderiv ℝ η x v * f x) 2 (volume.restrict D) :=
    L2Composition.bounded_smul_memLp hdm h.1 hdb
  refine ⟨hηf, hηg.add hdf, ?_⟩
  intro φ
  have htest := h.h1_multiplier_test ho hD hc hn hw φ
  have hi₁ := hηf.integrable_mul (test_fderiv_memLp (K := D) φ.smooth φ.compact v)
  have hi₂ := hηg.integrable_mul (test_memLp (K := D) φ.smooth φ.compact)
  have hi₃ := hdf.integrable_mul (test_memLp (K := D) φ.smooth φ.compact)
  have hl : (∫ x in D, η x * (f x * fderiv ℝ φ x v + g x * φ x)) =
      (∫ x in D, η x * f x * fderiv ℝ φ x v) + ∫ x in D, η x * g x * φ x := by
    have hs := integral_add hi₁ hi₂
    simp only [Pi.mul_apply] at hs
    rw [← hs]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by ring
  have hr : (∫ x in D, inner ℝ (gradient η x) ((f x * φ x) • v)) =
      ∫ x in D, fderiv ℝ η x v * f x * φ x := by
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      change inner ℝ (gradient η x) ((f x * φ x) • v) = fderiv ℝ η x v * f x * φ x
      rw [real_inner_smul_right, inner_gradient_left]
      ring
  have hs : (∫ x in D, (η x * g x + fderiv ℝ η x v * f x) * φ x) =
      (∫ x in D, η x * g x * φ x) + ∫ x in D, fderiv ℝ η x v * f x * φ x := by
    have hs := integral_add hi₂ hi₃
    simp only [Pi.mul_apply] at hs
    rw [← hs]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by ring
  rw [hl, hr] at htest
  rw [hs]
  linarith

end HotSpots.HasWeakPartial
