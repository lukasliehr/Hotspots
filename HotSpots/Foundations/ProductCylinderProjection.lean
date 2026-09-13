import HotSpots.Foundations.ProductCylinderSpectralGap
import HotSpots.Foundations.ProductProjectionExplicit

/-! The actual product ground projection, its L2 fiber-integral formula,
and the reaction-factor decomposition for the cylinder fiber heats. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
open MeasureTheory Set Filter
open scoped NNReal ENNReal

namespace HotSpots.ProductCylinderWeight

open WeightedSobolev

variable {n : ℕ} {A a ε : ℝ} {B : Set (Space n)}
  (hA : 0 < A) (ho : IsOpen B) (hb : Bornology.IsBounded B)
  (hc : Convex ℝ B) (hn : B.Nonempty) (hnDim : 0 < n)
  (WB : Weight B) [IsProbabilityMeasure WB.measure]

def intervalFiberProjection :
    ScalarL2 (productWeight (intervalWeight hA a ε) WB) →L[ℝ]
      ScalarL2 (productWeight (intervalWeight hA a ε) WB) :=
  Spectral.diagonal (fun ij : ℕ × ℕ => if ij.1 = 0 then 1 else 0)
    1 zero_le_one (fun ij => by split_ifs <;> norm_num)
    (productEigenBasis (a := a) (ε := ε) hA ho hb hc hn hnDim WB)

def transverseFiberProjection :
    ScalarL2 (productWeight (intervalWeight hA a ε) WB) →L[ℝ]
      ScalarL2 (productWeight (intervalWeight hA a ε) WB) :=
  Spectral.diagonal (fun ij : ℕ × ℕ => if ij.2 = 0 then 1 else 0)
    1 zero_le_one (fun ij => by split_ifs <;> norm_num)
    (productEigenBasis (a := a) (ε := ε) hA ho hb hc hn hnDim WB)

def productGroundProjection :
    ScalarL2 (productWeight (intervalWeight hA a ε) WB) →L[ℝ]
      ScalarL2 (productWeight (intervalWeight hA a ε) WB) :=
  Spectral.diagonal (fun ij : ℕ × ℕ => if ij = (0, 0) then 1 else 0)
    1 zero_le_one (fun ij => by split_ifs <;> norm_num)
    (productEigenBasis (a := a) (ε := ε) hA ho hb hc hn hnDim WB)

theorem intervalFiberProjection_basis (i j : ℕ) :
    intervalFiberProjection (a := a) (ε := ε)
        hA ho hb hc hn hnDim WB
        (productEigenBasis (a := a) (ε := ε)
          hA ho hb hc hn hnDim WB (i, j)) =
      (if i = 0 then (1 : ℝ) else 0) •
        productEigenBasis (a := a) (ε := ε)
          hA ho hb hc hn hnDim WB (i, j) := by
  unfold intervalFiberProjection
  apply Spectral.diagonal_basis

theorem transverseFiberProjection_basis (i j : ℕ) :
    transverseFiberProjection (a := a) (ε := ε)
        hA ho hb hc hn hnDim WB
        (productEigenBasis (a := a) (ε := ε)
          hA ho hb hc hn hnDim WB (i, j)) =
      (if j = 0 then (1 : ℝ) else 0) •
        productEigenBasis (a := a) (ε := ε)
          hA ho hb hc hn hnDim WB (i, j) := by
  unfold transverseFiberProjection
  apply Spectral.diagonal_basis

theorem productGroundProjection_basis (i j : ℕ) :
    productGroundProjection (a := a) (ε := ε)
        hA ho hb hc hn hnDim WB
        (productEigenBasis (a := a) (ε := ε)
          hA ho hb hc hn hnDim WB (i, j)) =
      (if (i, j) = (0, 0) then (1 : ℝ) else 0) •
        productEigenBasis (a := a) (ε := ε)
          hA ho hb hc hn hnDim WB (i, j) := by
  unfold productGroundProjection
  apply Spectral.diagonal_basis

theorem fiberProjections_comp :
    (intervalFiberProjection (a := a) (ε := ε)
      hA ho hb hc hn hnDim WB).comp
        (transverseFiberProjection (a := a) (ε := ε)
          hA ho hb hc hn hnDim WB) =
      productGroundProjection (a := a) (ε := ε)
        hA ho hb hc hn hnDim WB := by
  let b := productEigenBasis (a := a) (ε := ε)
    hA ho hb hc hn hnDim WB
  apply ContinuousLinearMap.ext_on (s := range b)
    (Submodule.dense_iff_topologicalClosure_eq_top.mpr b.dense_span)
  rintro _ ⟨⟨i, j⟩, rfl⟩
  rw [ContinuousLinearMap.comp_apply,
    transverseFiberProjection_basis (a := a) (ε := ε)
      hA ho hb hc hn hnDim WB i j, map_smul,
    intervalFiberProjection_basis (a := a) (ε := ε)
      hA ho hb hc hn hnDim WB i j,
    productGroundProjection_basis (a := a) (ε := ε)
      hA ho hb hc hn hnDim WB i j, smul_smul]
  by_cases hi : i = 0 <;> by_cases hj : j = 0 <;>
    simp [hi, hj, Prod.ext_iff]

def intervalGroundCoefficient
    (f : ScalarL2 (productWeight (intervalWeight hA a ε) WB)) : ScalarL2 WB :=
  L2Product.coefficientLp (intervalWeight hA a ε).measure WB.measure
    ((l2Equiv (intervalWeight hA a ε) WB).symm f)
    (intervalBasis hA a ε 0)

theorem intervalGroundCoefficient_ae
    (f : ScalarL2 (productWeight (intervalWeight hA a ε) WB)) :
    intervalGroundCoefficient (a := a) (ε := ε)
        hA WB f =ᵐ[WB.measure]
      fun y => ∫ x,
        (l2Equiv (intervalWeight hA a ε) WB).symm f (x, y) *
          intervalBasis hA a ε 0 x
        ∂(intervalWeight hA a ε).measure := by
  exact L2Product.coefficientLp_ae _ _ _ _

theorem product_ground_coefficient_inner
    (f : ScalarL2 (productWeight (intervalWeight hA a ε) WB)) (j : ℕ) :
    inner ℝ f
        (productEigenBasis (a := a) (ε := ε)
          hA ho hb hc hn hnDim WB (0, j)) =
      inner ℝ (intervalGroundCoefficient (a := a) (ε := ε)
        hA WB f)
        (transverseBasis ho hb hc hn hnDim WB j) := by
  let WI := intervalWeight hA a ε
  let L := l2Equiv WI WB
  let F := L.symm f
  let e := intervalBasis hA a ε 0
  let q := transverseBasis ho hb hc hn hnDim WB j
  have hiso := L.inner_map_map F (L2Product.product WI.measure WB.measure e q)
  rw [L.apply_symm_apply] at hiso
  have hcoeff := L2Product.inner_product_eq_coefficient_inner
    WI.measure WB.measure F e q
  change inner ℝ f
      (productEigenBasis (a := a) (ε := ε)
        hA ho hb hc hn hnDim WB (0, j)) = _
  rw [productBasis_apply]
  exact hiso.trans hcoeff

theorem intervalFiberProjection_l2_fiber
    (f : ScalarL2 (productWeight (intervalWeight hA a ε) WB)) :
    intervalFiberProjection (a := a) (ε := ε)
        hA ho hb hc hn hnDim WB f =
      l2Equiv (intervalWeight hA a ε) WB
        (L2Product.product (intervalWeight hA a ε).measure WB.measure
          (intervalBasis hA a ε 0)
          (intervalGroundCoefficient (a := a) (ε := ε)
            hA WB f)) := by
  let b := productEigenBasis (a := a) (ε := ε)
    hA ho hb hc hn hnDim WB
  change Spectral.diagonal
      (fun ij : ℕ × ℕ => if ij.1 = 0 then 1 else 0)
      1 zero_le_one _ b f = _
  apply Spectral.basis_ext b
  rintro ⟨i, j⟩
  rw [Spectral.diagonal_inner]
  change (if i = 0 then 1 else 0) * inner ℝ f (b (i, j)) = _
  rw [productBasis_apply, (l2Equiv (intervalWeight hA a ε) WB).inner_map_map,
    L2Product.product_inner]
  by_cases hi : i = 0
  · subst i
    rw [if_pos rfl, one_mul,
      real_inner_self_eq_norm_sq, (intervalBasis hA a ε).orthonormal.1,
      one_pow, one_mul]
    simpa only [productBasis_apply] using
      (product_ground_coefficient_inner (a := a) (ε := ε)
        hA ho hb hc hn hnDim WB f j)
  · rw [if_neg hi, zero_mul]
    have horth := (intervalBasis hA a ε).orthonormal.inner_eq_zero (Ne.symm hi)
    rw [horth, zero_mul]

theorem productGroundProjection_apply
    (f : ScalarL2 (productWeight (intervalWeight hA a ε) WB)) :
    productGroundProjection (a := a) (ε := ε)
        hA ho hb hc hn hnDim WB f =
      inner ℝ f (productEigenBasis (a := a) (ε := ε)
        hA ho hb hc hn hnDim WB (0, 0)) •
        productEigenBasis (a := a) (ε := ε)
          hA ho hb hc hn hnDim WB (0, 0) := by
  let b := productEigenBasis (a := a) (ε := ε)
    hA ho hb hc hn hnDim WB
  change Spectral.diagonal
      (fun ij : ℕ × ℕ => if ij = (0, 0) then 1 else 0)
      1 zero_le_one _ b f = _
  apply Spectral.basis_ext b
  rintro ⟨i, j⟩
  rw [Spectral.diagonal_inner, real_inner_smul_left]
  by_cases hij : (i, j) = (0, 0)
  · rcases Prod.ext_iff.mp hij with ⟨hi, hj⟩
    simp only [Prod.fst] at hi
    simp only [Prod.snd] at hj
    subst i
    subst j
    rw [if_pos rfl, one_mul, real_inner_self_eq_norm_sq,
      b.orthonormal.1, one_pow, mul_one]
  · rw [if_neg hij]
    have horth := b.orthonormal.inner_eq_zero (Ne.symm hij)
    rw [horth]
    simp

theorem actual_groundProjection_eq_product (hd : SmoothGraphDensity WB)
    {γ : ℝ} (hγ : 0 < γ)
    (hmode : ∀ {ij : ℕ × ℕ}, ij ≠ (0, 0) →
      Interval.mixedValue hA (intervalWeight hA a ε) 0 + γ ≤
        productEigenValue (a := a) (ε := ε)
          hA ho hb hc hn hnDim WB ij)
    (f : ScalarL2 (productWeight (intervalWeight hA a ε) WB)) :
    Spectral.groundProjection
        (Cylinder.mixedSpectrum hA ho hb hc hn
          (productWeight (intervalWeight hA a ε) WB)).basis f =
      productGroundProjection (a := a) (ε := ε)
        hA ho hb hc hn hnDim WB f := by
  let W := productWeight (intervalWeight hA a ε) WB
  let J := Cylinder.mixedInclusion hA ho hb hc hn W
  let s := Cylinder.mixedSpectrum hA ho hb hc hn W
  let α := Interval.mixedValue hA (intervalWeight hA a ε) 0
  obtain ⟨hzero, hnext⟩ := mixed_ground_next_gap_of_modes (a := a) (ε := ε)
    hA ho hb hc hn hnDim WB hd hγ hmode
  have hstrict : Cylinder.mixedValue hA ho hb hc hn W 0 <
      Cylinder.mixedValue hA ho hb hc hn W 1 := by linarith
  have hstrict' : Variational.formValue
      (V := Cylinder.mixedSpace hA ho hb hc hn
        (productWeight (intervalWeight hA a ε) WB))
      (H := ScalarL2 (productWeight (intervalWeight hA a ε) WB))
      (Cylinder.mixedInclusion hA ho hb hc hn
        (productWeight (intervalWeight hA a ε) WB))
      (Cylinder.mixedSpectrum hA ho hb hc hn
        (productWeight (intervalWeight hA a ε) WB)) 0 <
      Variational.formValue
        (V := Cylinder.mixedSpace hA ho hb hc hn
          (productWeight (intervalWeight hA a ε) WB))
        (H := ScalarL2 (productWeight (intervalWeight hA a ε) WB))
        (Cylinder.mixedInclusion hA ho hb hc hn
          (productWeight (intervalWeight hA a ε) WB))
        (Cylinder.mixedSpectrum hA ho hb hc hn
          (productWeight (intervalWeight hA a ε) WB)) 1 := hstrict
  have hp : Variational.IsEigenfunction J
      (Cylinder.mixedValue hA ho hb hc hn W 0)
      (productFormVector (a := a) (ε := ε)
        hA ho hb hc hn hnDim WB hd 0 0) := by
    rw [hzero]
    simpa only [α, WeightedSobolev.convexSpectrum_zero, add_zero] using
      (productFormVector_eigen (a := a) (ε := ε)
        hA ho hb hc hn hnDim WB hd 0 0)
  have hp' : Variational.IsEigenfunction
      (V := Cylinder.mixedSpace hA ho hb hc hn
        (productWeight (intervalWeight hA a ε) WB))
      (H := ScalarL2 (productWeight (intervalWeight hA a ε) WB))
      (Cylinder.mixedInclusion hA ho hb hc hn
        (productWeight (intervalWeight hA a ε) WB))
      (Variational.formValue
        (V := Cylinder.mixedSpace hA ho hb hc hn
          (productWeight (intervalWeight hA a ε) WB))
        (H := ScalarL2 (productWeight (intervalWeight hA a ε) WB))
        (Cylinder.mixedInclusion hA ho hb hc hn
          (productWeight (intervalWeight hA a ε) WB))
        (Cylinder.mixedSpectrum hA ho hb hc hn
          (productWeight (intervalWeight hA a ε) WB)) 0)
      (productFormVector (a := a) (ε := ε)
        hA ho hb hc hn hnDim WB hd 0 0) := hp
  have hformula := Variational.groundProjection_formula
    (V := Cylinder.mixedSpace hA ho hb hc hn
      (productWeight (intervalWeight hA a ε) WB))
    (H := ScalarL2 (productWeight (intervalWeight hA a ε) WB))
    (Cylinder.mixedInclusion hA ho hb hc hn
      (productWeight (intervalWeight hA a ε) WB))
    (Cylinder.mixedSpectrum hA ho hb hc hn
      (productWeight (intervalWeight hA a ε) WB)) hstrict' hp' f
  rw [productFormVector_scalar (a := a) (ε := ε)
      hA ho hb hc hn hnDim WB hd 0 0,
    (productEigenBasis (a := a) (ε := ε)
      hA ho hb hc hn hnDim WB).orthonormal.1, one_pow, div_one] at hformula
  rw [productGroundProjection_apply (a := a) (ε := ε)
    hA ho hb hc hn hnDim WB f]
  exact hformula

theorem productHeat_rescaled_projection_bound
    {γ : ℝ} (hγ : 0 < γ)
    (hmode : ∀ {ij : ℕ × ℕ}, ij ≠ (0, 0) →
      Interval.mixedValue hA (intervalWeight hA a ε) 0 + γ ≤
        productEigenValue (a := a) (ε := ε)
          hA ho hb hc hn hnDim WB ij)
    (t : ℝ≥0)
    (f : ScalarL2 (productWeight (intervalWeight hA a ε) WB)) :
    ‖Real.exp (Interval.mixedValue hA (intervalWeight hA a ε) 0 * (t : ℝ)) •
        productHeat (a := a) (ε := ε) hA ho hb hc hn hnDim WB t f -
      productGroundProjection (a := a) (ε := ε)
        hA ho hb hc hn hnDim WB f‖ ≤
      Real.exp (-γ * (t : ℝ)) * ‖f‖ := by
  let b := productEigenBasis (a := a) (ε := ε)
    hA ho hb hc hn hnDim WB
  let α := Interval.mixedValue hA (intervalWeight hA a ε) 0
  let d : ℕ × ℕ → ℝ := fun ij =>
    Real.exp (α * (t : ℝ)) * Spectral.heatFactor
      (productEigenValue (a := a) (ε := ε)
        hA ho hb hc hn hnDim WB ij) t -
      (if ij = (0, 0) then 1 else 0)
  let C := Real.exp (-γ * (t : ℝ))
  have hC : 0 ≤ C := (Real.exp_pos _).le
  have hd : ∀ ij, |d ij| ≤ C := by
    intro ij
    by_cases hij : ij = (0, 0)
    · subst ij
      simp only [d, if_pos, productEigenValue_ground (a := a) (ε := ε)
        hA ho hb hc hn hnDim WB, Spectral.heatFactor, α]
      rw [← Real.exp_add]
      have hz : Interval.mixedValue hA (intervalWeight hA a ε) 0 * (t : ℝ) +
          -Interval.mixedValue hA (intervalWeight hA a ε) 0 * (t : ℝ) = 0 := by ring
      rw [hz, Real.exp_zero]
      simpa using hC
    · have hg := hmode hij
      simp only [d, if_neg hij, sub_zero, abs_of_pos
        (mul_pos (Real.exp_pos _) (Spectral.heatFactor_pos _ _))]
      unfold Spectral.heatFactor C
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have ht : 0 ≤ (t : ℝ) := t.coe_nonneg
      nlinarith
  have heq : Real.exp (α * (t : ℝ)) •
        productHeat (a := a) (ε := ε) hA ho hb hc hn hnDim WB t f -
      productGroundProjection (a := a) (ε := ε)
        hA ho hb hc hn hnDim WB f =
      Spectral.diagonal d C hC hd b f := by
    apply Spectral.basis_ext b
    intro ij
    have hheat : inner ℝ
        (productHeat (a := a) (ε := ε)
          hA ho hb hc hn hnDim WB t f) (b ij) =
        Spectral.heatFactor
          (productEigenValue (a := a) (ε := ε)
            hA ho hb hc hn hnDim WB ij) t * inner ℝ f (b ij) := by
      exact Spectral.heat_inner b
        (productEigenValue (a := a) (ε := ε)
          hA ho hb hc hn hnDim WB)
        (productEigenValue_nonneg (a := a) (ε := ε)
          hA ho hb hc hn hnDim WB) t f ij
    have hproj : inner ℝ
        (productGroundProjection (a := a) (ε := ε)
          hA ho hb hc hn hnDim WB f) (b ij) =
        (if ij = (0, 0) then 1 else 0) * inner ℝ f (b ij) := by
      exact Spectral.diagonal_inner _ _ _ _ b f ij
    rw [inner_sub_left, real_inner_smul_left, hheat, hproj,
      Spectral.diagonal_inner]
    dsimp only [d]
    ring
  rw [heq]
  exact Spectral.diagonal_norm_le d C hC hd b f

theorem actual_product_heat_rescaled_projection_bound (hd : SmoothGraphDensity WB)
    {γ : ℝ} (hγ : 0 < γ)
    (hmode : ∀ {ij : ℕ × ℕ}, ij ≠ (0, 0) →
      Interval.mixedValue hA (intervalWeight hA a ε) 0 + γ ≤
        productEigenValue (a := a) (ε := ε)
          hA ho hb hc hn hnDim WB ij)
    (t : ℝ≥0)
    (f : ScalarL2 (productWeight (intervalWeight hA a ε) WB)) :
    ‖Real.exp (Interval.mixedValue hA (intervalWeight hA a ε) 0 * (t : ℝ)) •
        Cylinder.mixedHeat hA ho hb hc hn
          (productWeight (intervalWeight hA a ε) WB) t f -
      Spectral.groundProjection
        (Cylinder.mixedSpectrum hA ho hb hc hn
          (productWeight (intervalWeight hA a ε) WB)).basis f‖ ≤
      Real.exp (-γ * (t : ℝ)) * ‖f‖ := by
  rw [mixedHeat_eq_productHeat (a := a) (ε := ε)
      hA ho hb hc hn hnDim WB hd t,
    actual_groundProjection_eq_product (a := a) (ε := ε)
      hA ho hb hc hn hnDim WB hd hγ hmode f]
  exact productHeat_rescaled_projection_bound (a := a) (ε := ε)
    hA ho hb hc hn hnDim WB hγ hmode t f

theorem actual_reaction_projection_identity (hd : SmoothGraphDensity WB)
    (t : ℝ≥0) (δ : ℝ) :
    Real.exp ((Interval.mixedValue hA (intervalWeight hA a ε) 0 + δ) * (t : ℝ)) •
        Cylinder.mixedHeat hA ho hb hc hn
          (productWeight (intervalWeight hA a ε) WB) t -
      productGroundProjection (a := a) (ε := ε)
        hA ho hb hc hn hnDim WB =
      Real.exp (δ * (t : ℝ)) •
          (Real.exp (Interval.mixedValue hA (intervalWeight hA a ε) 0 * (t : ℝ)) •
            intervalFiberHeat (a := a) (ε := ε)
              hA ho hb hc hn hnDim WB t -
            intervalFiberProjection (a := a) (ε := ε)
              hA ho hb hc hn hnDim WB).comp
            (transverseFiberHeat (a := a) (ε := ε)
              hA ho hb hc hn hnDim WB t) +
        Real.exp (δ * (t : ℝ)) •
          (intervalFiberProjection (a := a) (ε := ε)
            hA ho hb hc hn hnDim WB).comp
            (transverseFiberHeat (a := a) (ε := ε)
              hA ho hb hc hn hnDim WB t -
            transverseFiberProjection (a := a) (ε := ε)
              hA ho hb hc hn hnDim WB) +
        (Real.exp (δ * (t : ℝ)) - 1) •
          (intervalFiberProjection (a := a) (ε := ε)
            hA ho hb hc hn hnDim WB).comp
            (transverseFiberProjection (a := a) (ε := ε)
              hA ho hb hc hn hnDim WB) := by
  rw [actual_product_heat_fiber_composition (a := a) (ε := ε)
      hA ho hb hc hn hnDim WB hd t,
    ← fiberProjections_comp (a := a) (ε := ε)
      hA ho hb hc hn hnDim WB]
  exact ProductProjection.reaction_projection_identity _ _ _ _ _ _ _ _
    (by rfl)

end HotSpots.ProductCylinderWeight
