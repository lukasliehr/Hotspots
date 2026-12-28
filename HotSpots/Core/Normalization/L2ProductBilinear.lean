import HotSpots.Core.ProductMixing.L2ProductBasis
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! The concrete L2 product is a continuous bilinear map, including its time derivative. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
namespace HotSpots.L2Product
variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
  (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem product_add_left (f h : Lp ℝ 2 μ) (g : Lp ℝ 2 ν) :
    product μ ν (f + h) g = product μ ν f g + product μ ν h g := by
  apply Lp.ext
  filter_upwards [product_ae μ ν (f + h) g, product_ae μ ν f g, product_ae μ ν h g,
    Lp.coeFn_add (product μ ν f g) (product μ ν h g),
    (measurePreserving_fst (μ := μ) (ν := ν)).quasiMeasurePreserving.ae_eq (Lp.coeFn_add f h)]
    with z hp hf hh ha hs
  simp only [Function.comp_apply, Pi.add_apply] at hs
  simp only [hp, ha, Pi.add_apply, hs, hf, hh, add_mul]

theorem product_add_right (f : Lp ℝ 2 μ) (g h : Lp ℝ 2 ν) :
    product μ ν f (g + h) = product μ ν f g + product μ ν f h := by
  apply Lp.ext
  filter_upwards [product_ae μ ν f (g + h), product_ae μ ν f g, product_ae μ ν f h,
    Lp.coeFn_add (product μ ν f g) (product μ ν f h),
    (measurePreserving_snd (μ := μ) (ν := ν)).quasiMeasurePreserving.ae_eq (Lp.coeFn_add g h)]
    with z hp hg hh ha hs
  simp only [Function.comp_apply, Pi.add_apply] at hs
  simp only [hp, ha, Pi.add_apply, hs, hg, hh, mul_add]

theorem product_smul_left (c : ℝ) (f : Lp ℝ 2 μ) (g : Lp ℝ 2 ν) :
    product μ ν (c • f) g = c • product μ ν f g := by
  apply Lp.ext
  filter_upwards [product_ae μ ν (c • f) g, product_ae μ ν f g,
    Lp.coeFn_smul c (product μ ν f g),
    (measurePreserving_fst (μ := μ) (ν := ν)).quasiMeasurePreserving.ae_eq (Lp.coeFn_smul c f)]
    with z hp hf hc hs
  simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul] at hs
  simp only [hp, hc, Pi.smul_apply, hs, hf, smul_eq_mul, mul_assoc]

theorem product_smul_right (c : ℝ) (f : Lp ℝ 2 μ) (g : Lp ℝ 2 ν) :
    product μ ν f (c • g) = c • product μ ν f g := by
  apply Lp.ext
  filter_upwards [product_ae μ ν f (c • g), product_ae μ ν f g,
    Lp.coeFn_smul c (product μ ν f g),
    (measurePreserving_snd (μ := μ) (ν := ν)).quasiMeasurePreserving.ae_eq (Lp.coeFn_smul c g)]
    with z hp hg hc hs
  simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul] at hs
  simp only [hp, hc, Pi.smul_apply, hs, hg, smul_eq_mul]
  ring

def productLinear : Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 2 ν →ₗ[ℝ] Lp ℝ 2 (μ.prod ν) where
  toFun f := { toFun := product μ ν f
               map_add' := product_add_right μ ν f
               map_smul' := fun c g => product_smul_right μ ν c f g }
  map_add' f h := by apply LinearMap.ext; intro g; exact product_add_left μ ν f h g
  map_smul' c f := by apply LinearMap.ext; intro g; exact product_smul_left μ ν c f g

def productBilinear : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 (μ.prod ν) :=
  (productLinear μ ν).mkContinuous₂ 1 (fun f g => by
    change ‖product μ ν f g‖ ≤ 1 * ‖f‖ * ‖g‖
    rw [product_norm, one_mul])

theorem product_hasDerivAt {f : ℝ → Lp ℝ 2 μ} {g : ℝ → Lp ℝ 2 ν}
    {f' : Lp ℝ 2 μ} {g' : Lp ℝ 2 ν} {t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun r => product μ ν (f r) (g r))
      (product μ ν (f t) g' + product μ ν f' (g t)) t :=
  (productBilinear μ ν).hasDerivAt_of_bilinear (fun _ => hf) (fun _ => hg)

end HotSpots.L2Product
