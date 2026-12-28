import HotSpots.Barrel.OuterTrace.BoundedWeakMultiplier
import HotSpots.Core.SpectralGap.CylinderAxialLift
import HotSpots.Spectrum.Forms.CylinderMixedSpace
import HotSpots.Sobolev.Calculus.CylinderTraceMultiplier
import HotSpots.Core.Normalization.CylinderTransverseLift
import HotSpots.Core.Interval.IntervalNormalizedClassicalEigen

/-! Product graph vectors built from a classical mixed interval eigenvector
and an arbitrary transverse weighted graph vector. The construction lives in
the actual Euclidean cylinder graph and proves the killed-face trace exactly. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open MeasureTheory Set Filter
open scoped Topology ContDiff NNReal

namespace HotSpots.ProductCylinderWeight

open WeightedSobolev RealLine

variable {n : ℕ} {A α : ℝ} {B : Set (Space n)} {w fI gI : ℝ → ℝ}

def classicalSlope (c : ClassicalFlux A α w fI gI) (t : ℝ) : ℝ := c.flux t / w t

theorem classicalSlope_continuousOn (hw : ContinuousOn w (Icc 0 A))
    (hp : ∀ t ∈ Icc 0 A, 0 < w t) (c : ClassicalFlux A α w fI gI) :
    ContinuousOn (classicalSlope c) (Icc 0 A) :=
  c.flux_contDiff.continuousOn.div hw (fun t ht => (hp t ht).ne')

theorem classical_value_hasDerivAt (c : ClassicalFlux A α w fI gI)
    {t : ℝ} (ht : t ∈ Ioo 0 A) : HasDerivAt c.value (classicalSlope c t) t :=
  (c.value_derivative t (Ioo_subset_Icc_self ht)).hasDerivAt
    (Icc_mem_nhds ht.1 ht.2)

def transversePart (WI : Weight (Interval.domain A)) (WB : Weight B)
    [IsProbabilityMeasure WI.measure] [IsProbabilityMeasure WB.measure]
    (hd : SmoothGraphDensity WB) (v : graph WB) : graph (productWeight WI WB) :=
  transverseGraphLift WI WB hd v

def productHasH1Gradient (hA : 0 < A) (ho : IsOpen B)
    (hb : Bornology.IsBounded B) (hc : Convex ℝ B) (hn : B.Nonempty)
    (WI : Weight (Interval.domain A)) (WB : Weight B)
    [IsProbabilityMeasure WI.measure] [IsProbabilityMeasure WB.measure]
    (hw : ContinuousOn w (Icc 0 A)) (hp : ∀ t ∈ Icc 0 A, 0 < w t)
    (c : ClassicalFlux A α w fI gI) (hd : SmoothGraphDensity WB) (v : graph WB) :
    HasH1Gradient (Cylinder.domain A B)
      (fun z => Cylinder.axialLift n c.value z *
        scalarMap (productWeight WI WB) (transversePart WI WB hd v) z)
      (fun z => Cylinder.axialLift n c.value z •
          gradientMap (productWeight WI WB) (transversePart WI WB hd v) z +
        scalarMap (productWeight WI WB) (transversePart WI WB hd v) z •
          Cylinder.axialGradient n (classicalSlope c) z) := by
  have haxial : HasH1Gradient (Cylinder.domain A B)
      (Cylinder.axialLift n c.value) (Cylinder.axialGradient n (classicalSlope c)) :=
    Cylinder.axialLift_hasH1Gradient ho hb c.value_contDiff.continuousOn
      (classicalSlope_continuousOn hw hp c)
      (fun t ht => classical_value_hasDerivAt c ht)
  have htrans := hasH1Gradient (productWeight WI WB) (transversePart WI WB hd v)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    c.value_contDiff.continuousOn
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (classicalSlope_continuousOn hw hp c)
  have hvalueBound : ∀ᵐ z ∂volume.restrict (Cylinder.domain A B),
      ‖Cylinder.axialLift n c.value z‖ ≤ C := by
    filter_upwards [ae_restrict_mem (Cylinder.domain_open ho).measurableSet] with z hz
    exact hC _ (Ioo_subset_Icc_self hz.1)
  have hgradientBound : ∀ᵐ z ∂volume.restrict (Cylinder.domain A B),
      ‖Cylinder.axialGradient n (classicalSlope c) z‖ ≤ M := by
    filter_upwards [ae_restrict_mem (Cylinder.domain_open ho).measurableSet] with z hz
    rw [Cylinder.axialGradient_norm]
    exact hM _ (Ioo_subset_Icc_self hz.1)
  exact HasH1Gradient.bounded_weak_mul (Cylinder.domain_open ho)
    (Cylinder.domain_bounded hb) (Cylinder.domain_convex hc)
    (Cylinder.domain_nonempty hA hn) htrans haxial hvalueBound hgradientBound

def productGraph (hA : 0 < A) (ho : IsOpen B) (hb : Bornology.IsBounded B)
    (hc : Convex ℝ B) (hn : B.Nonempty) (WI : Weight (Interval.domain A))
    (WB : Weight B) [IsProbabilityMeasure WI.measure] [IsProbabilityMeasure WB.measure]
    (hw : ContinuousOn w (Icc 0 A)) (hp : ∀ t ∈ Icc 0 A, 0 < w t)
    (c : ClassicalFlux A α w fI gI) (hd : SmoothGraphDensity WB) (v : graph WB) :
    graph (productWeight WI WB) :=
  ofHasH1Gradient (productWeight WI WB)
    (productHasH1Gradient hA ho hb hc hn WI WB hw hp c hd v)

theorem productGraph_scalar_base (hA : 0 < A) (ho : IsOpen B)
    (hb : Bornology.IsBounded B) (hc : Convex ℝ B) (hn : B.Nonempty)
    (WI : Weight (Interval.domain A)) (WB : Weight B)
    [IsProbabilityMeasure WI.measure] [IsProbabilityMeasure WB.measure]
    (hw : ContinuousOn w (Icc 0 A)) (hp : ∀ t ∈ Icc 0 A, 0 < w t)
    (c : ClassicalFlux A α w fI gI) (hd : SmoothGraphDensity WB) (v : graph WB) :
    scalarMap (productWeight WI WB) (productGraph hA ho hb hc hn WI WB hw hp c hd v)
      =ᵐ[(productWeight WI WB).measure]
      (fun z => Cylinder.axialLift n c.value z *
        scalarMap (productWeight WI WB) (transversePart WI WB hd v) z) :=
  scalar_ofHasH1Gradient (productWeight WI WB)
    (productHasH1Gradient hA ho hb hc hn WI WB hw hp c hd v)

theorem productGraph_gradient_base (hA : 0 < A) (ho : IsOpen B)
    (hb : Bornology.IsBounded B) (hc : Convex ℝ B) (hn : B.Nonempty)
    (WI : Weight (Interval.domain A)) (WB : Weight B)
    [IsProbabilityMeasure WI.measure] [IsProbabilityMeasure WB.measure]
    (hw : ContinuousOn w (Icc 0 A)) (hp : ∀ t ∈ Icc 0 A, 0 < w t)
    (c : ClassicalFlux A α w fI gI) (hd : SmoothGraphDensity WB) (v : graph WB) :
    gradientMap (productWeight WI WB) (productGraph hA ho hb hc hn WI WB hw hp c hd v)
      =ᵐ[(productWeight WI WB).measure]
      (fun z => Cylinder.axialLift n c.value z •
          gradientMap (productWeight WI WB) (transversePart WI WB hd v) z +
        scalarMap (productWeight WI WB) (transversePart WI WB hd v) z •
          Cylinder.axialGradient n (classicalSlope c) z) :=
  gradient_ofHasH1Gradient (productWeight WI WB)
    (productHasH1Gradient hA ho hb hc hn WI WB hw hp c hd v)

theorem productGraph_scalar (hA : 0 < A) (ho : IsOpen B)
    (hb : Bornology.IsBounded B) (hc : Convex ℝ B) (hn : B.Nonempty)
    (WI : Weight (Interval.domain A)) (WB : Weight B)
    [IsProbabilityMeasure WI.measure] [IsProbabilityMeasure WB.measure]
    (hw : ContinuousOn w (Icc 0 A)) (hp : ∀ t ∈ Icc 0 A, 0 < w t)
    (c : ClassicalFlux A α w fI gI) (hd : SmoothGraphDensity WB) (v : graph WB) :
    scalarMap (productWeight WI WB) (productGraph hA ho hb hc hn WI WB hw hp c hd v)
      =ᵐ[(productWeight WI WB).measure]
      (fun z => c.value (Cylinder.axial n z) * scalarMap WB v (Cylinder.transverse n z)) := by
  filter_upwards [productGraph_scalar_base hA ho hb hc hn WI WB hw hp c hd v,
    transverseGraphLift_scalar WI WB hd v] with z hz hv
  change scalarMap (productWeight WI WB) (transversePart WI WB hd v) z =
    scalarMap WB v (Cylinder.transverse n z) at hv
  rw [hz, hv]
  rfl

theorem productGraph_gradient (hA : 0 < A) (ho : IsOpen B)
    (hb : Bornology.IsBounded B) (hc : Convex ℝ B) (hn : B.Nonempty)
    (WI : Weight (Interval.domain A)) (WB : Weight B)
    [IsProbabilityMeasure WI.measure] [IsProbabilityMeasure WB.measure]
    (hw : ContinuousOn w (Icc 0 A)) (hp : ∀ t ∈ Icc 0 A, 0 < w t)
    (c : ClassicalFlux A α w fI gI) (hd : SmoothGraphDensity WB) (v : graph WB) :
    gradientMap (productWeight WI WB) (productGraph hA ho hb hc hn WI WB hw hp c hd v)
      =ᵐ[(productWeight WI WB).measure]
      (fun z => c.value (Cylinder.axial n z) •
          Cylinder.transverseLift n (gradientMap WB v (Cylinder.transverse n z)) +
        scalarMap WB v (Cylinder.transverse n z) •
          Cylinder.axialGradient n (classicalSlope c) z) := by
  filter_upwards [productGraph_gradient_base hA ho hb hc hn WI WB hw hp c hd v,
    transverseGraphLift_scalar WI WB hd v,
    transverseGraphLift_gradient WI WB hd v] with z hz hv hG
  change scalarMap (productWeight WI WB) (transversePart WI WB hd v) z =
    scalarMap WB v (Cylinder.transverse n z) at hv
  change gradientMap (productWeight WI WB) (transversePart WI WB hd v) z =
    Cylinder.transverseLift n (gradientMap WB v (Cylinder.transverse n z)) at hG
  rw [hz, hv, hG]
  rfl

theorem productGraph_mem_mixed (hA : 0 < A) (ho : IsOpen B)
    (hb : Bornology.IsBounded B) (hc : Convex ℝ B) (hn : B.Nonempty)
    (WI : Weight (Interval.domain A)) (WB : Weight B)
    [IsProbabilityMeasure WI.measure] [IsProbabilityMeasure WB.measure]
    (hw : ContinuousOn w (Icc 0 A)) (hp : ∀ t ∈ Icc 0 A, 0 < w t)
    (c : ClassicalFlux A α w fI gI) (hd : SmoothGraphDensity WB) (v : graph WB)
    (hc0 : c.value 0 = 0) :
    productGraph hA ho hb hc hn WI WB hw hp c hd v ∈
      Cylinder.mixedSpace hA ho hb hc hn (productWeight WI WB) := by
  rw [Cylinder.mem_mixedSpace]
  have htrace := Cylinder.weightedTrace_mul_of_continuousOn hA ho hb hc hn false
    (productWeight WI WB) (transversePart WI WB hd v)
    (productGraph hA ho hb hc hn WI WB hw hp c hd v)
    (Cylinder.axialLift_continuousOn_closure c.value_contDiff.continuousOn)
    (productGraph_scalar_base hA ho hb hc hn WI WB hw hp c hd v)
  apply Lp.ext
  filter_upwards [htrace, Lp.coeFn_zero ℝ 2 (volume.restrict B)] with y hy hz
  rw [hy, hz]
  change c.value 0 * _ = 0
  rw [hc0, zero_mul]

def productMixedVector (hA : 0 < A) (ho : IsOpen B) (hb : Bornology.IsBounded B)
    (hc : Convex ℝ B) (hn : B.Nonempty) (WI : Weight (Interval.domain A))
    (WB : Weight B) [IsProbabilityMeasure WI.measure] [IsProbabilityMeasure WB.measure]
    (hw : ContinuousOn w (Icc 0 A)) (hp : ∀ t ∈ Icc 0 A, 0 < w t)
    (c : ClassicalFlux A α w fI gI) (hd : SmoothGraphDensity WB) (v : graph WB)
    (hc0 : c.value 0 = 0) : Cylinder.mixedSpace hA ho hb hc hn (productWeight WI WB) :=
  ⟨productGraph hA ho hb hc hn WI WB hw hp c hd v,
    productGraph_mem_mixed hA ho hb hc hn WI WB hw hp c hd v hc0⟩

theorem productMixedVector_scalar (hA : 0 < A) (ho : IsOpen B)
    (hb : Bornology.IsBounded B) (hc : Convex ℝ B) (hn : B.Nonempty)
    (WI : Weight (Interval.domain A)) (WB : Weight B)
    [IsProbabilityMeasure WI.measure] [IsProbabilityMeasure WB.measure]
    (hw : ContinuousOn w (Icc 0 A)) (hp : ∀ t ∈ Icc 0 A, 0 < w t)
    (c : ClassicalFlux A α w fI gI) (hd : SmoothGraphDensity WB) (v : graph WB)
    (hc0 : c.value 0 = 0) :
    Cylinder.mixedInclusion hA ho hb hc hn (productWeight WI WB)
        (productMixedVector hA ho hb hc hn WI WB hw hp c hd v hc0)
      =ᵐ[(productWeight WI WB).measure]
      (fun z => c.value (Cylinder.axial n z) * scalarMap WB v (Cylinder.transverse n z)) :=
  productGraph_scalar hA ho hb hc hn WI WB hw hp c hd v

end HotSpots.ProductCylinderWeight
