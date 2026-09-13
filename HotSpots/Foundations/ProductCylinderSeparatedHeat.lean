import HotSpots.Foundations.ProductCylinderHeat
import HotSpots.Foundations.L2ProductBilinear

/-! Exact factorization of the actual product-cylinder heat on arbitrary separated L2 data. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
open MeasureTheory Set Filter
open scoped NNReal
namespace HotSpots.ProductCylinderWeight
open WeightedSobolev

variable {n : ℕ} {A : ℝ} {B : Set (Space n)}
  (WI : Weight (Interval.domain A)) (WB : Weight B)
  [IsProbabilityMeasure WI.measure] [IsProbabilityMeasure WB.measure]

def separated (f : ScalarL2 WI) (g : ScalarL2 WB) : ScalarL2 (productWeight WI WB) :=
  l2Equiv WI WB (L2Product.product WI.measure WB.measure f g)

theorem separated_ae (f : ScalarL2 WI) (g : ScalarL2 WB) :
    separated WI WB f g =ᵐ[(productWeight WI WB).measure]
      (fun z => f (coordinate n z).1 * g (coordinate n z).2) := by
  exact (l2Equiv_ae WI WB _).trans
    ((coordinate_weighted WI WB).quasiMeasurePreserving.ae_eq
      (L2Product.product_ae WI.measure WB.measure f g))

theorem separated_inner (f h : ScalarL2 WI) (g k : ScalarL2 WB) :
    inner ℝ (separated WI WB f g) (separated WI WB h k) = inner ℝ f h * inner ℝ g k :=
  ((l2Equiv WI WB).inner_map_map _ _).trans (L2Product.product_inner WI.measure WB.measure f h g k)

theorem separated_norm (f : ScalarL2 WI) (g : ScalarL2 WB) :
    ‖separated WI WB f g‖ = ‖f‖ * ‖g‖ :=
  ((l2Equiv WI WB).norm_map _).trans (L2Product.product_norm WI.measure WB.measure f g)

omit [IsProbabilityMeasure WI.measure] in
theorem mixedHeat_separated {a ε : ℝ} (hA : 0 < A) (ho : IsOpen B) (hb : Bornology.IsBounded B)
    (hc : Convex ℝ B) (hn : B.Nonempty) (hnDim : 0 < n) (hd : SmoothGraphDensity WB)
    (t : ℝ≥0) (f : ScalarL2 (intervalWeight hA a ε)) (g : ScalarL2 WB) :
    Cylinder.mixedHeat hA ho hb hc hn (productWeight (intervalWeight hA a ε) WB) t
      (separated (intervalWeight hA a ε) WB f g) =
    separated (intervalWeight hA a ε) WB (Interval.mixedHeat hA (intervalWeight hA a ε) t f)
      (neumannHeat WB hnDim ho hb hc hn t g) := by
  let bI := intervalBasis hA a ε
  let bB := transverseBasis ho hb hc hn hnDim WB
  let bp := productEigenBasis (a := a) (ε := ε) hA ho hb hc hn hnDim WB
  rw [mixedHeat_eq_productHeat (a := a) (ε := ε) hA ho hb hc hn hnDim WB hd]
  apply Spectral.basis_ext bp
  rintro ⟨i, j⟩
  have hi : inner ℝ (Interval.mixedHeat hA (intervalWeight hA a ε) t f) (bI i) =
      Spectral.heatFactor (Interval.mixedValue hA (intervalWeight hA a ε) i) t * inner ℝ f (bI i) :=
    Spectral.heat_inner bI (Interval.mixedValue hA (intervalWeight hA a ε))
      (Interval.mixedValue_nonneg hA (intervalWeight hA a ε)) t f i
  have hj : inner ℝ (neumannHeat WB hnDim ho hb hc hn t g) (bB j) =
      Spectral.heatFactor (Variational.formValue (V := graph WB) (H := ScalarL2 WB) (scalarMap WB)
        (transverseSpectrum ho hb hc hn hnDim WB) j) t * inner ℝ g (bB j) :=
    Spectral.heat_inner bB
      (Variational.formValue (V := graph WB) (H := ScalarL2 WB) (scalarMap WB)
        (transverseSpectrum ho hb hc hn hnDim WB))
      (Variational.formValue_nonneg (V := graph WB) (H := ScalarL2 WB) (scalarMap WB)
        (transverseSpectrum ho hb hc hn hnDim WB) (scalarMap_norm_le_one WB)) t g j
  change inner ℝ (Spectral.heat bp
    (productEigenValue (a := a) (ε := ε) hA ho hb hc hn hnDim WB)
    (productEigenValue_nonneg (a := a) (ε := ε) hA ho hb hc hn hnDim WB) t _) _ = _
  rw [Spectral.heat_inner]
  rw [show bp (i, j) = separated (intervalWeight hA a ε) WB (bI i) (bB j) from
    productBasis_apply _ _ _ _ i j]
  change Spectral.heatFactor _ t * inner ℝ (separated _ _ f g) (separated _ _ (bI i) (bB j)) =
    inner ℝ (separated _ _ _ _) (separated _ _ (bI i) (bB j))
  rw [separated_inner, separated_inner, hi, hj]
  unfold productEigenValue Spectral.heatFactor
  rw [show -(Interval.mixedValue hA (intervalWeight hA a ε) i +
      Variational.formValue (V := graph WB) (H := ScalarL2 WB) (scalarMap WB)
        (transverseSpectrum ho hb hc hn hnDim WB) j) * (t : ℝ) =
      -Interval.mixedValue hA (intervalWeight hA a ε) i * (t : ℝ) +
      -Variational.formValue (V := graph WB) (H := ScalarL2 WB) (scalarMap WB)
        (transverseSpectrum ho hb hc hn hnDim WB) j * (t : ℝ) by ring, Real.exp_add]
  ring

end HotSpots.ProductCylinderWeight
