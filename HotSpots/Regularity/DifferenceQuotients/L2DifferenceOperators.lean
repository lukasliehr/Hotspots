import HotSpots.Regularity.DifferenceQuotients.L2TranslationAverage

/-! Actual L2 difference quotients and their exact translated-test identity. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology

namespace HotSpots.L2Translation
variable {d : ℕ}

def translateIsometry (h : Space d) : Scalar d →ₗᵢ[ℝ] Scalar d :=
  Lp.compMeasurePreservingₗᵢ ℝ (translationMap h) (measurePreserving_sub_right volume h)

theorem translateIsometry_apply (h : Space d) (f : Scalar d) :
    translateIsometry h f = translate f h := rfl

theorem translate_translate (f : Scalar d) (a b : Space d) :
    translate (translate f a) b = translate f (a + b) := by
  apply Lp.ext
  filter_upwards [translate_ae (translate f a) b,
    (measurePreserving_sub_right volume b).quasiMeasurePreserving.ae_eq (translate_ae f a),
    translate_ae f (a + b)] with x h₁ h₂ h₃
  change translate (translate f a) b x = translate f (a + b) x
  simp only [Function.comp_def] at h₂
  rw [h₁, h₂, h₃]
  congr 1
  abel

theorem inner_translate (f g : Scalar d) (h : Space d) :
    inner ℝ (translate f h) g = inner ℝ f (translate g (-h)) := by
  have he := (translateIsometry h).inner_map_map f (translate g (-h))
  simpa only [translateIsometry_apply, translate_translate, neg_add_cancel, translate_zero] using he

def difference (f : Scalar d) (v : Space d) (h : ℝ) : Scalar d :=
  h⁻¹ • (translate f (-(h • v)) - f)

theorem difference_ae (f : Scalar d) (v : Space d) (h : ℝ) :
    difference f v h =ᵐ[volume] (fun x => (f (x + h • v) - f x) / h) := by
  filter_upwards [Lp.coeFn_smul h⁻¹ (translate f (-(h • v)) - f),
    Lp.coeFn_sub (translate f (-(h • v))) f, translate_ae f (-(h • v))] with x hs hd ht
  change (h⁻¹ • (translate f (-(h • v)) - f)) x = _
  simp only [Pi.smul_apply, Pi.sub_apply] at hs hd
  rw [hs, hd, ht]
  simp only [sub_neg_eq_add, smul_eq_mul, div_eq_mul_inv, mul_comm]

theorem difference_zero (f : Scalar d) (v : Space d) : difference f v 0 = 0 := by
  simp [difference]

theorem inner_difference (f g : Scalar d) (v : Space d) (h : ℝ) :
    inner ℝ (difference f v h) g = -inner ℝ f (difference g v (-h)) := by
  simp only [difference, real_inner_smul_left, real_inner_smul_right, inner_sub_left,
    inner_sub_right, inner_translate, neg_inv, neg_smul, neg_neg]
  ring

end HotSpots.L2Translation
