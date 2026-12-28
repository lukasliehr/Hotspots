import HotSpots.Barrel.Angular.ProductL2Projection
import HotSpots.Core.SpectralGap.L2Covariance
import HotSpots.Sobolev.Cylinder.L2Sections
import HotSpots.Heat.Approximation.HilbertProductBasis

/-! A concrete Hilbert basis of scalar `L²` on a product probability measure.

The basis vectors are pointwise products of basis representatives.  Completeness
is proved by the countable fiber-coefficient argument, so no tensor-product
spectral theorem is assumed. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.L2Product

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
  (μ : Measure α) (ν : Measure β) [SFinite μ] [SFinite ν]
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem product_memLp (f : Lp ℝ 2 μ) (g : Lp ℝ 2 ν) :
    MemLp (fun z : α × β => f z.1 * g z.2) 2 (μ.prod ν) := by
  have hf : MemLp (fun z : α × β => f z.1) 2 (μ.prod ν) :=
    (Lp.memLp f).comp_measurePreserving measurePreserving_fst
  have hg : MemLp (fun z : α × β => g z.2) 2 (μ.prod ν) :=
    (Lp.memLp g).comp_measurePreserving measurePreserving_snd
  apply (memLp_two_iff_integrable_sq (hf.1.mul hg.1)).mpr
  have hi := (Lp.memLp f).integrable_sq.mul_prod (Lp.memLp g).integrable_sq
  simpa only [Pi.mul_apply, mul_pow] using hi

def product (f : Lp ℝ 2 μ) (g : Lp ℝ 2 ν) : Lp ℝ 2 (μ.prod ν) :=
  (product_memLp μ ν f g).toLp (fun z => f z.1 * g z.2)

theorem product_ae (f : Lp ℝ 2 μ) (g : Lp ℝ 2 ν) :
    product μ ν f g =ᵐ[μ.prod ν] (fun z => f z.1 * g z.2) :=
  (product_memLp μ ν f g).coeFn_toLp

theorem product_inner (f₁ f₂ : Lp ℝ 2 μ) (g₁ g₂ : Lp ℝ 2 ν) :
    inner ℝ (product μ ν f₁ g₁) (product μ ν f₂ g₂) =
      inner ℝ f₁ f₂ * inner ℝ g₁ g₂ := by
  rw [L2.inner_def, L2.inner_def, L2.inner_def]
  have he : (fun z => inner ℝ (product μ ν f₁ g₁ z) (product μ ν f₂ g₂ z)) =ᵐ[μ.prod ν]
      (fun z => (f₂ z.1 * f₁ z.1) * (g₂ z.2 * g₁ z.2)) := by
    filter_upwards [product_ae μ ν f₁ g₁, product_ae μ ν f₂ g₂] with z h₁ h₂
    rw [h₁, h₂]
    simp only [RCLike.inner_apply, conj_trivial]
    ring
  rw [integral_congr_ae he]
  simp only [RCLike.inner_apply, conj_trivial]
  change (∫ z, (fun x => f₂ x * f₁ x) z.1 * (fun y => g₂ y * g₁ y) z.2 ∂μ.prod ν) = _
  exact integral_prod_mul (μ := μ) (ν := ν) (fun x => f₂ x * f₁ x)
    (fun y => g₂ y * g₁ y)

theorem product_norm (f : Lp ℝ 2 μ) (g : Lp ℝ 2 ν) :
    ‖product μ ν f g‖ = ‖f‖ * ‖g‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  rw [← real_inner_self_eq_norm_sq, product_inner, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq]
  ring

def family (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) (c : HilbertBasis ℕ ℝ (Lp ℝ 2 ν)) :
    ℕ × ℕ → Lp ℝ 2 (μ.prod ν) := fun ij => product μ ν (b ij.1) (c ij.2)

theorem family_orthonormal (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ))
    (c : HilbertBasis ℕ ℝ (Lp ℝ 2 ν)) : Orthonormal ℝ (family μ ν b c) := by
  apply orthonormal_iff_ite.mpr
  intro i j
  change inner ℝ (product μ ν (b i.1) (c i.2)) (product μ ν (b j.1) (c j.2)) = _
  rw [product_inner, orthonormal_iff_ite.mp b.orthonormal,
    orthonormal_iff_ite.mp c.orthonormal]
  by_cases h₁ : i.1 = j.1 <;> by_cases h₂ : i.2 = j.2 <;>
    simp [h₁, h₂, Prod.ext_iff]

def coefficient (F : Lp ℝ 2 (μ.prod ν)) (f : Lp ℝ 2 μ) (y : β) : ℝ :=
  ∫ x, F (x, y) * f x ∂μ

theorem coefficient_memLp (F : Lp ℝ 2 (μ.prod ν)) (f : Lp ℝ 2 μ) :
    MemLp (coefficient μ ν F f) 2 ν := by
  let fup : Lp ℝ 2 (μ.prod ν) := ProductAverage.liftMap μ ν f
  have hprod : Integrable (fun z : α × β => F z * f z.1) (μ.prod ν) := by
    have he : fup =ᵐ[μ.prod ν] (fun z => f z.1) := ProductAverage.liftMap_ae μ ν f
    exact (Lp.memLp F).integrable_mul ((Lp.memLp fup).ae_eq he)
  have hm : AEStronglyMeasurable (coefficient μ ν F f) ν := by
    change AEStronglyMeasurable (fun y => ∫ x, F (x, y) * f x ∂μ) ν
    simpa only [Prod.swap_prod_mk] using hprod.1.prod_swap.integral_prod_right'
  apply (memLp_two_iff_integrable_sq hm).mpr
  have hsection := L2Sections.memLp_left_ae (Lp.memLp F)
  have hbound : ∀ᵐ y ∂ν, (coefficient μ ν F f y) ^ 2 ≤
      (∫ x, (F (x, y)) ^ 2 ∂μ) * ‖f‖ ^ 2 := by
    filter_upwards [hsection] with y hy
    have hc := FiniteMean.integral_mul_sq_le hy (Lp.memLp f)
    have hfnorm : (∫ x, (f x) ^ 2 ∂μ) = ‖f‖ ^ 2 := by
      calc
        _ = ∫ x, ‖f x‖ ^ 2 ∂μ := by
          apply integral_congr_ae
          filter_upwards [] with x
          rw [Real.norm_eq_abs, sq_abs]
        _ = _ := (BoundedWeight.l2_norm_sq_integral f).symm
    rw [hfnorm] at hc
    exact hc
  apply Integrable.mono'
    ((L2Sections.integral_sq_left_integrable (Lp.memLp F)).mul_const (‖f‖ ^ 2)) (hm.pow 2)
  filter_upwards [hbound] with y hy
  calc
    |(coefficient μ ν F f ^ 2) y| = coefficient μ ν F f y ^ 2 := by
      rw [Pi.pow_apply, abs_of_nonneg (sq_nonneg _)]
    _ ≤ _ := by simpa only [Real.norm_eq_abs, sq_abs] using hy

def coefficientLp (F : Lp ℝ 2 (μ.prod ν)) (f : Lp ℝ 2 μ) : Lp ℝ 2 ν :=
  (coefficient_memLp μ ν F f).toLp (coefficient μ ν F f)

theorem coefficientLp_ae (F : Lp ℝ 2 (μ.prod ν)) (f : Lp ℝ 2 μ) :
    coefficientLp μ ν F f =ᵐ[ν] coefficient μ ν F f :=
  (coefficient_memLp μ ν F f).coeFn_toLp

theorem inner_product_eq_coefficient_inner (F : Lp ℝ 2 (μ.prod ν))
    (f : Lp ℝ 2 μ) (g : Lp ℝ 2 ν) :
    inner ℝ F (product μ ν f g) = inner ℝ (coefficientLp μ ν F f) g := by
  rw [L2.inner_def, L2.inner_def]
  have he : (fun z => inner ℝ (F z) (product μ ν f g z)) =ᵐ[μ.prod ν]
      (fun z => F z * (f z.1 * g z.2)) := by
    filter_upwards [product_ae μ ν f g] with z hz
    rw [hz]
    simp only [RCLike.inner_apply, conj_trivial]
    ring
  rw [integral_congr_ae he]
  have hi : Integrable (fun z : α × β => F z * (f z.1 * g z.2)) (μ.prod ν) :=
    (L2.integrable_inner (𝕜 := ℝ) F (product μ ν f g)).congr he
  rw [integral_prod_symm _ hi]
  apply integral_congr_ae
  filter_upwards [coefficientLp_ae μ ν F f] with y hy
  rw [hy]
  unfold coefficient
  simp only [RCLike.inner_apply, conj_trivial]
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with x
  ring

theorem family_complete (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ))
    (c : HilbertBasis ℕ ℝ (Lp ℝ 2 ν)) :
    (Submodule.span ℝ (range (family μ ν b c)))ᗮ = ⊥ := by
  apply le_antisymm ?_ bot_le
  intro F hF
  have hcoeff (i : ℕ) : coefficientLp μ ν F (b i) = 0 := by
    apply HilbertWeak.eq_zero_of_basis_inner c
    intro j
    have horth := (Submodule.mem_orthogonal _ _).mp hF _
      (Submodule.subset_span (mem_range_self (i, j)))
    change inner ℝ (product μ ν (b i) (c j)) F = 0 at horth
    have horth' : inner ℝ F (product μ ν (b i) (c j)) = 0 := by
      simpa only [real_inner_comm] using horth
    rw [inner_product_eq_coefficient_inner] at horth'
    simpa only [real_inner_comm] using horth'
  have hcoeffae (i : ℕ) : ∀ᵐ y ∂ν, coefficient μ ν F (b i) y = 0 := by
    have he := coefficientLp_ae μ ν F (b i)
    rw [hcoeff i] at he
    exact he.symm.trans (Lp.coeFn_zero ℝ 2 ν)
  have hsections := L2Sections.memLp_left_ae (Lp.memLp F)
  have hall : ∀ᵐ y ∂ν, ∀ i : ℕ, coefficient μ ν F (b i) y = 0 :=
    ae_all_iff.mpr hcoeffae
  have hzero : ∀ᵐ y ∂ν, ∀ᵐ x ∂μ, F (x, y) = 0 := by
    filter_upwards [hsections, hall] with y hy halli
    let Fy : Lp ℝ 2 μ := hy.toLp (fun x => F (x, y))
    have hFy : Fy = 0 := by
      apply HilbertWeak.eq_zero_of_basis_inner b
      intro i
      rw [L2.inner_def]
      have hrep := hy.coeFn_toLp
      have he : (fun x => inner ℝ (b i x) (Fy x)) =ᵐ[μ]
          (fun x => F (x, y) * b i x) := by
        filter_upwards [hrep] with x hx
        rw [hx]
        simp only [RCLike.inner_apply, conj_trivial]
      rw [integral_congr_ae he]
      exact halli i
    have hrep : Fy =ᵐ[μ] (fun x => F (x, y)) := hy.coeFn_toLp
    rw [hFy] at hrep
    exact hrep.symm.trans (Lp.coeFn_zero ℝ 2 μ)
  have hnormsq : ‖F‖ ^ 2 = 0 := by
    rw [BoundedWeight.l2_norm_sq_integral, integral_prod_symm _ (Lp.memLp F).norm.integrable_sq]
    apply integral_eq_zero_of_ae
    filter_upwards [hzero] with y hy
    rw [integral_congr_ae (hy.mono fun x hx => by rw [hx, norm_zero, zero_pow (by decide)])]
    simp
  have hnorm : ‖F‖ = 0 := by nlinarith [norm_nonneg F]
  exact norm_eq_zero.mp hnorm

def basis (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) (c : HilbertBasis ℕ ℝ (Lp ℝ 2 ν)) :
    HilbertBasis (ℕ × ℕ) ℝ (Lp ℝ 2 (μ.prod ν)) :=
  HilbertBasis.mkOfOrthogonalEqBot (family_orthonormal μ ν b c) (family_complete μ ν b c)

@[simp] theorem basis_apply (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ))
    (c : HilbertBasis ℕ ℝ (Lp ℝ 2 ν)) (i j : ℕ) :
    basis μ ν b c (i, j) = product μ ν (b i) (c j) := by
  change HilbertBasis.mkOfOrthogonalEqBot (family_orthonormal μ ν b c)
      (family_complete μ ν b c) (i, j) = _
  rw [show ⇑(HilbertBasis.mkOfOrthogonalEqBot (family_orthonormal μ ν b c)
      (family_complete μ ν b c)) = family μ ν b c from
    HilbertBasis.coe_mkOfOrthogonalEqBot _ _]
  rfl

end HotSpots.L2Product
