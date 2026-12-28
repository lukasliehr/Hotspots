import HotSpots.Core.ProductMixing.ProductCylinderEigenbasis
import HotSpots.Heat.Semigroup.CylinderMixedHeatOrder
import HotSpots.Core.ProductMixing.CylinderMixedHeatEigen

/-! Identification of the actual mixed cylinder heat with the commuting
interval and transverse diagonal fiber heats on the complete product basis. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
open MeasureTheory Set Filter
open scoped NNReal ENNReal

namespace HotSpots.ProductCylinderWeight

open WeightedSobolev

variable {n : ℕ} {A a ε : ℝ} {B : Set (Space n)}
  (hA : 0 < A) (ho : IsOpen B) (hb : Bornology.IsBounded B)
  (hc : Convex ℝ B) (hn : B.Nonempty) (hnDim : 0 < n)
  (WB : Weight B) [IsProbabilityMeasure WB.measure]

abbrev productEigenBasis : HilbertBasis (ℕ × ℕ) ℝ
    (ScalarL2 (productWeight (intervalWeight hA a ε) WB)) :=
  productBasis (intervalWeight hA a ε) WB (intervalBasis hA a ε)
    (transverseBasis ho hb hc hn hnDim WB)

def productEigenValue (ij : ℕ × ℕ) : ℝ :=
  Interval.mixedValue hA (intervalWeight hA a ε) ij.1 +
    Variational.formValue (scalarMap WB) (transverseSpectrum ho hb hc hn hnDim WB) ij.2

theorem productEigenValue_nonneg (ij : ℕ × ℕ) :
    0 ≤ productEigenValue (a := a) (ε := ε) hA ho hb hc hn hnDim WB ij :=
  add_nonneg (Interval.mixedValue_nonneg hA (intervalWeight hA a ε) ij.1)
    (Variational.formValue_nonneg (scalarMap WB)
      (transverseSpectrum ho hb hc hn hnDim WB) (scalarMap_norm_le_one WB) ij.2)

def productHeat (t : ℝ≥0) :
    ScalarL2 (productWeight (intervalWeight hA a ε) WB) →L[ℝ]
      ScalarL2 (productWeight (intervalWeight hA a ε) WB) :=
  Spectral.heat (productEigenBasis (a := a) (ε := ε) hA ho hb hc hn hnDim WB)
    (productEigenValue (a := a) (ε := ε) hA ho hb hc hn hnDim WB)
    (productEigenValue_nonneg (a := a) (ε := ε) hA ho hb hc hn hnDim WB) t

def intervalFiberHeat (t : ℝ≥0) :
    ScalarL2 (productWeight (intervalWeight hA a ε) WB) →L[ℝ]
      ScalarL2 (productWeight (intervalWeight hA a ε) WB) :=
  Spectral.heat (productEigenBasis (a := a) (ε := ε) hA ho hb hc hn hnDim WB)
    (fun ij => Interval.mixedValue hA (intervalWeight hA a ε) ij.1)
    (fun ij => Interval.mixedValue_nonneg hA (intervalWeight hA a ε) ij.1) t

def transverseFiberHeat (t : ℝ≥0) :
    ScalarL2 (productWeight (intervalWeight hA a ε) WB) →L[ℝ]
      ScalarL2 (productWeight (intervalWeight hA a ε) WB) :=
  Spectral.heat (productEigenBasis (a := a) (ε := ε) hA ho hb hc hn hnDim WB)
    (fun ij => Variational.formValue (scalarMap WB)
      (transverseSpectrum ho hb hc hn hnDim WB) ij.2)
    (fun ij => Variational.formValue_nonneg (scalarMap WB)
      (transverseSpectrum ho hb hc hn hnDim WB) (scalarMap_norm_le_one WB) ij.2) t

theorem mixedHeat_productFormVector (hd : SmoothGraphDensity WB) (t : ℝ≥0) (i j : ℕ) :
    Cylinder.mixedHeat hA ho hb hc hn (productWeight (intervalWeight hA a ε) WB) t
        (Cylinder.mixedInclusion hA ho hb hc hn (productWeight (intervalWeight hA a ε) WB)
          (productFormVector (a := a) (ε := ε) hA ho hb hc hn hnDim WB hd i j)) =
      Spectral.heatFactor
          (productEigenValue (a := a) (ε := ε) hA ho hb hc hn hnDim WB (i, j)) t •
        Cylinder.mixedInclusion hA ho hb hc hn
          (productWeight (intervalWeight hA a ε) WB)
          (productFormVector (a := a) (ε := ε) hA ho hb hc hn hnDim WB hd i j) := by
  exact Cylinder.mixedHeat_eigenfunction hA ho hb hc hn
    (productWeight (intervalWeight hA a ε) WB) t
    (productFormVector_eigen (a := a) (ε := ε)
      hA ho hb hc hn hnDim WB hd i j)

theorem mixedHeat_productBasis (hd : SmoothGraphDensity WB) (t : ℝ≥0) (i j : ℕ) :
    Cylinder.mixedHeat hA ho hb hc hn (productWeight (intervalWeight hA a ε) WB) t
        (productEigenBasis (a := a) (ε := ε) hA ho hb hc hn hnDim WB (i, j)) =
      Spectral.heatFactor
          (productEigenValue (a := a) (ε := ε) hA ho hb hc hn hnDim WB (i, j)) t •
        productEigenBasis (a := a) (ε := ε) hA ho hb hc hn hnDim WB (i, j) := by
  have h := mixedHeat_productFormVector (a := a) (ε := ε)
    hA ho hb hc hn hnDim WB hd t i j
  rw [productFormVector_scalar (a := a) (ε := ε)
    hA ho hb hc hn hnDim WB hd i j] at h
  exact h

theorem mixedHeat_eq_productHeat (hd : SmoothGraphDensity WB) (t : ℝ≥0) :
    Cylinder.mixedHeat hA ho hb hc hn (productWeight (intervalWeight hA a ε) WB) t =
      productHeat (a := a) (ε := ε) hA ho hb hc hn hnDim WB t := by
  let b := productEigenBasis (a := a) (ε := ε) hA ho hb hc hn hnDim WB
  apply ContinuousLinearMap.ext_on (s := range b)
    (Submodule.dense_iff_topologicalClosure_eq_top.mpr b.dense_span)
  rintro _ ⟨⟨i, j⟩, rfl⟩
  rw [mixedHeat_productBasis (a := a) (ε := ε) hA ho hb hc hn hnDim WB hd t i j]
  exact Spectral.heat_basis b
    (productEigenValue (a := a) (ε := ε) hA ho hb hc hn hnDim WB)
    (productEigenValue_nonneg (a := a) (ε := ε) hA ho hb hc hn hnDim WB) t (i, j) |>.symm

theorem productHeat_fiber_composition (t : ℝ≥0) :
    productHeat (a := a) (ε := ε) hA ho hb hc hn hnDim WB t =
      (intervalFiberHeat (a := a) (ε := ε) hA ho hb hc hn hnDim WB t).comp
        (transverseFiberHeat (a := a) (ε := ε) hA ho hb hc hn hnDim WB t) := by
  let b := productEigenBasis (a := a) (ε := ε) hA ho hb hc hn hnDim WB
  apply ContinuousLinearMap.ext_on (s := range b)
    (Submodule.dense_iff_topologicalClosure_eq_top.mpr b.dense_span)
  rintro _ ⟨⟨i, j⟩, rfl⟩
  let α := Interval.mixedValue hA (intervalWeight hA a ε) i
  let β := Variational.formValue (scalarMap WB)
    (transverseSpectrum ho hb hc hn hnDim WB) j
  have hprod : productHeat (a := a) (ε := ε) hA ho hb hc hn hnDim WB t (b (i, j)) =
      Spectral.heatFactor (α + β) t • b (i, j) := by
    exact Spectral.heat_basis b
      (productEigenValue (a := a) (ε := ε) hA ho hb hc hn hnDim WB)
      (productEigenValue_nonneg (a := a) (ε := ε) hA ho hb hc hn hnDim WB) t (i, j)
  have htrans : transverseFiberHeat (a := a) (ε := ε)
      hA ho hb hc hn hnDim WB t (b (i, j)) =
      Spectral.heatFactor β t • b (i, j) := by
    exact Spectral.heat_basis b
      (fun ij => Variational.formValue (scalarMap WB)
        (transverseSpectrum ho hb hc hn hnDim WB) ij.2)
      (fun ij => Variational.formValue_nonneg (scalarMap WB)
        (transverseSpectrum ho hb hc hn hnDim WB) (scalarMap_norm_le_one WB) ij.2) t (i, j)
  have hint : intervalFiberHeat (a := a) (ε := ε)
      hA ho hb hc hn hnDim WB t (b (i, j)) =
      Spectral.heatFactor α t • b (i, j) := by
    exact Spectral.heat_basis b
      (fun ij => Interval.mixedValue hA (intervalWeight hA a ε) ij.1)
      (fun ij => Interval.mixedValue_nonneg hA (intervalWeight hA a ε) ij.1) t (i, j)
  rw [hprod, ContinuousLinearMap.comp_apply, htrans, map_smul, hint, smul_smul]
  congr 1
  unfold Spectral.heatFactor
  rw [show -(α + β) * (t : ℝ) = -α * (t : ℝ) + -β * (t : ℝ) by ring,
    Real.exp_add]
  exact mul_comm _ _

theorem actual_product_heat_fiber_composition (hd : SmoothGraphDensity WB) (t : ℝ≥0) :
    Cylinder.mixedHeat hA ho hb hc hn (productWeight (intervalWeight hA a ε) WB) t =
      (intervalFiberHeat (a := a) (ε := ε) hA ho hb hc hn hnDim WB t).comp
        (transverseFiberHeat (a := a) (ε := ε) hA ho hb hc hn hnDim WB t) := by
  rw [mixedHeat_eq_productHeat (a := a) (ε := ε) hA ho hb hc hn hnDim WB hd t,
    productHeat_fiber_composition (a := a) (ε := ε) hA ho hb hc hn hnDim WB t]

theorem actual_product_heat_nonnegative (t : ℝ≥0)
    (f : ScalarL2 (productWeight (intervalWeight hA a ε) WB))
    (hf : ∀ᵐ z ∂(productWeight (intervalWeight hA a ε) WB).measure, 0 ≤ f z) :
    ∀ᵐ z ∂(productWeight (intervalWeight hA a ε) WB).measure,
      0 ≤ Cylinder.mixedHeat hA ho hb hc hn
        (productWeight (intervalWeight hA a ε) WB) t f z :=
  Cylinder.mixedHeat_nonnegative hA ho hb hc hn
    (productWeight (intervalWeight hA a ε) WB) t f hf

theorem actual_product_heat_eLpNorm_top_le (t : ℝ≥0)
    (f : ScalarL2 (productWeight (intervalWeight hA a ε) WB))
    (hf : MemLp f (⊤ : ENNReal) (productWeight (intervalWeight hA a ε) WB).measure) :
    eLpNorm (Cylinder.mixedHeat hA ho hb hc hn
      (productWeight (intervalWeight hA a ε) WB) t f) (⊤ : ENNReal)
        (productWeight (intervalWeight hA a ε) WB).measure ≤
      eLpNorm f (⊤ : ENNReal) (productWeight (intervalWeight hA a ε) WB).measure :=
  Cylinder.mixedHeat_eLpNorm_top_le hA ho hb hc hn
    (productWeight (intervalWeight hA a ε) WB) t f hf

end HotSpots.ProductCylinderWeight
