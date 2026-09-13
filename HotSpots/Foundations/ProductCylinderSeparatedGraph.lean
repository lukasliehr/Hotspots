import HotSpots.Foundations.BoundedWeakMultiplier
import HotSpots.Foundations.CylinderAxialLift
import HotSpots.Foundations.CylinderMixedSpace
import HotSpots.Foundations.CylinderTraceMultiplier
import HotSpots.Foundations.CylinderTransverseLift
import HotSpots.Foundations.IntervalNormalizedClassicalEigen

/-! Product graph vectors built from a continuously differentiable interval function
and an arbitrary transverse weighted graph vector. The construction lives in
the actual Euclidean cylinder graph and proves the killed-face trace exactly. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open MeasureTheory Set Filter
open scoped Topology ContDiff NNReal

namespace HotSpots.ProductCylinderWeight

open WeightedSobolev RealLine

variable {n : ℕ} {A : ℝ} {B : Set (Space n)} {f g : ℝ → ℝ}

def separatedTransversePart (WI : Weight (Interval.domain A)) (WB : Weight B)
    [IsProbabilityMeasure WI.measure] [IsProbabilityMeasure WB.measure]
    (hd : SmoothGraphDensity WB) (v : graph WB) : graph (productWeight WI WB) :=
  transverseGraphLift WI WB hd v

def separatedHasH1Gradient (hA : 0 < A) (ho : IsOpen B)
    (hb : Bornology.IsBounded B) (hc : Convex ℝ B) (hn : B.Nonempty)
    (WI : Weight (Interval.domain A)) (WB : Weight B)
    [IsProbabilityMeasure WI.measure] [IsProbabilityMeasure WB.measure]
    (hf : ContinuousOn f (Icc 0 A)) (hg : ContinuousOn g (Icc 0 A))
    (hderiv : ∀ t ∈ Ioo 0 A, HasDerivAt f (g t) t) (hd : SmoothGraphDensity WB) (v : graph WB) :
    HasH1Gradient (Cylinder.domain A B)
      (fun z => Cylinder.axialLift n f z *
        scalarMap (productWeight WI WB) (separatedTransversePart WI WB hd v) z)
      (fun z => Cylinder.axialLift n f z •
          gradientMap (productWeight WI WB) (separatedTransversePart WI WB hd v) z +
        scalarMap (productWeight WI WB) (separatedTransversePart WI WB hd v) z •
          Cylinder.axialGradient n g z) := by
  have haxial : HasH1Gradient (Cylinder.domain A B)
      (Cylinder.axialLift n f) (Cylinder.axialGradient n g) :=
    Cylinder.axialLift_hasH1Gradient ho hb hf
      hg
      hderiv
  have htrans := hasH1Gradient (productWeight WI WB) (separatedTransversePart WI WB hd v)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    hf
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    hg
  have hvalueBound : ∀ᵐ z ∂volume.restrict (Cylinder.domain A B),
      ‖Cylinder.axialLift n f z‖ ≤ C := by
    filter_upwards [ae_restrict_mem (Cylinder.domain_open ho).measurableSet] with z hz
    exact hC _ (Ioo_subset_Icc_self hz.1)
  have hgradientBound : ∀ᵐ z ∂volume.restrict (Cylinder.domain A B),
      ‖Cylinder.axialGradient n g z‖ ≤ M := by
    filter_upwards [ae_restrict_mem (Cylinder.domain_open ho).measurableSet] with z hz
    rw [Cylinder.axialGradient_norm]
    exact hM _ (Ioo_subset_Icc_self hz.1)
  exact HasH1Gradient.bounded_weak_mul (Cylinder.domain_open ho)
    (Cylinder.domain_bounded hb) (Cylinder.domain_convex hc)
    (Cylinder.domain_nonempty hA hn) htrans haxial hvalueBound hgradientBound

def separatedGraph (hA : 0 < A) (ho : IsOpen B) (hb : Bornology.IsBounded B)
    (hc : Convex ℝ B) (hn : B.Nonempty) (WI : Weight (Interval.domain A))
    (WB : Weight B) [IsProbabilityMeasure WI.measure] [IsProbabilityMeasure WB.measure]
    (hf : ContinuousOn f (Icc 0 A)) (hg : ContinuousOn g (Icc 0 A))
    (hderiv : ∀ t ∈ Ioo 0 A, HasDerivAt f (g t) t) (hd : SmoothGraphDensity WB) (v : graph WB) :
    graph (productWeight WI WB) :=
  ofHasH1Gradient (productWeight WI WB)
    (separatedHasH1Gradient hA ho hb hc hn WI WB hf hg hderiv hd v)

theorem separatedGraph_scalar_base (hA : 0 < A) (ho : IsOpen B)
    (hb : Bornology.IsBounded B) (hc : Convex ℝ B) (hn : B.Nonempty)
    (WI : Weight (Interval.domain A)) (WB : Weight B)
    [IsProbabilityMeasure WI.measure] [IsProbabilityMeasure WB.measure]
    (hf : ContinuousOn f (Icc 0 A)) (hg : ContinuousOn g (Icc 0 A))
    (hderiv : ∀ t ∈ Ioo 0 A, HasDerivAt f (g t) t) (hd : SmoothGraphDensity WB) (v : graph WB) :
    scalarMap (productWeight WI WB) (separatedGraph hA ho hb hc hn WI WB hf hg hderiv hd v)
      =ᵐ[(productWeight WI WB).measure]
      (fun z => Cylinder.axialLift n f z *
        scalarMap (productWeight WI WB) (separatedTransversePart WI WB hd v) z) :=
  scalar_ofHasH1Gradient (productWeight WI WB)
    (separatedHasH1Gradient hA ho hb hc hn WI WB hf hg hderiv hd v)

theorem separatedGraph_gradient_base (hA : 0 < A) (ho : IsOpen B)
    (hb : Bornology.IsBounded B) (hc : Convex ℝ B) (hn : B.Nonempty)
    (WI : Weight (Interval.domain A)) (WB : Weight B)
    [IsProbabilityMeasure WI.measure] [IsProbabilityMeasure WB.measure]
    (hf : ContinuousOn f (Icc 0 A)) (hg : ContinuousOn g (Icc 0 A))
    (hderiv : ∀ t ∈ Ioo 0 A, HasDerivAt f (g t) t) (hd : SmoothGraphDensity WB) (v : graph WB) :
    gradientMap (productWeight WI WB) (separatedGraph hA ho hb hc hn WI WB hf hg hderiv hd v)
      =ᵐ[(productWeight WI WB).measure]
      (fun z => Cylinder.axialLift n f z •
          gradientMap (productWeight WI WB) (separatedTransversePart WI WB hd v) z +
        scalarMap (productWeight WI WB) (separatedTransversePart WI WB hd v) z •
          Cylinder.axialGradient n g z) :=
  gradient_ofHasH1Gradient (productWeight WI WB)
    (separatedHasH1Gradient hA ho hb hc hn WI WB hf hg hderiv hd v)

theorem separatedGraph_scalar (hA : 0 < A) (ho : IsOpen B)
    (hb : Bornology.IsBounded B) (hc : Convex ℝ B) (hn : B.Nonempty)
    (WI : Weight (Interval.domain A)) (WB : Weight B)
    [IsProbabilityMeasure WI.measure] [IsProbabilityMeasure WB.measure]
    (hf : ContinuousOn f (Icc 0 A)) (hg : ContinuousOn g (Icc 0 A))
    (hderiv : ∀ t ∈ Ioo 0 A, HasDerivAt f (g t) t) (hd : SmoothGraphDensity WB) (v : graph WB) :
    scalarMap (productWeight WI WB) (separatedGraph hA ho hb hc hn WI WB hf hg hderiv hd v)
      =ᵐ[(productWeight WI WB).measure]
      (fun z => f (Cylinder.axial n z) * scalarMap WB v (Cylinder.transverse n z)) := by
  filter_upwards [separatedGraph_scalar_base hA ho hb hc hn WI WB hf hg hderiv hd v,
    transverseGraphLift_scalar WI WB hd v] with z hz hv
  change scalarMap (productWeight WI WB) (separatedTransversePart WI WB hd v) z =
    scalarMap WB v (Cylinder.transverse n z) at hv
  rw [hz, hv]
  rfl

theorem separatedGraph_gradient (hA : 0 < A) (ho : IsOpen B)
    (hb : Bornology.IsBounded B) (hc : Convex ℝ B) (hn : B.Nonempty)
    (WI : Weight (Interval.domain A)) (WB : Weight B)
    [IsProbabilityMeasure WI.measure] [IsProbabilityMeasure WB.measure]
    (hf : ContinuousOn f (Icc 0 A)) (hg : ContinuousOn g (Icc 0 A))
    (hderiv : ∀ t ∈ Ioo 0 A, HasDerivAt f (g t) t) (hd : SmoothGraphDensity WB) (v : graph WB) :
    gradientMap (productWeight WI WB) (separatedGraph hA ho hb hc hn WI WB hf hg hderiv hd v)
      =ᵐ[(productWeight WI WB).measure]
      (fun z => f (Cylinder.axial n z) •
          Cylinder.transverseLift n (gradientMap WB v (Cylinder.transverse n z)) +
        scalarMap WB v (Cylinder.transverse n z) •
          Cylinder.axialGradient n g z) := by
  filter_upwards [separatedGraph_gradient_base hA ho hb hc hn WI WB hf hg hderiv hd v,
    transverseGraphLift_scalar WI WB hd v,
    transverseGraphLift_gradient WI WB hd v] with z hz hv hG
  change scalarMap (productWeight WI WB) (separatedTransversePart WI WB hd v) z =
    scalarMap WB v (Cylinder.transverse n z) at hv
  change gradientMap (productWeight WI WB) (separatedTransversePart WI WB hd v) z =
    Cylinder.transverseLift n (gradientMap WB v (Cylinder.transverse n z)) at hG
  rw [hz, hv, hG]
  rfl

theorem separatedGraph_mem_mixed (hA : 0 < A) (ho : IsOpen B)
    (hb : Bornology.IsBounded B) (hc : Convex ℝ B) (hn : B.Nonempty)
    (WI : Weight (Interval.domain A)) (WB : Weight B)
    [IsProbabilityMeasure WI.measure] [IsProbabilityMeasure WB.measure]
    (hf : ContinuousOn f (Icc 0 A)) (hg : ContinuousOn g (Icc 0 A))
    (hderiv : ∀ t ∈ Ioo 0 A, HasDerivAt f (g t) t) (hd : SmoothGraphDensity WB) (v : graph WB)
    (hc0 : f 0 = 0) :
    separatedGraph hA ho hb hc hn WI WB hf hg hderiv hd v ∈
      Cylinder.mixedSpace hA ho hb hc hn (productWeight WI WB) := by
  rw [Cylinder.mem_mixedSpace]
  have htrace := Cylinder.weightedTrace_mul_of_continuousOn hA ho hb hc hn false
    (productWeight WI WB) (separatedTransversePart WI WB hd v)
    (separatedGraph hA ho hb hc hn WI WB hf hg hderiv hd v)
    (Cylinder.axialLift_continuousOn_closure hf)
    (separatedGraph_scalar_base hA ho hb hc hn WI WB hf hg hderiv hd v)
  apply Lp.ext
  filter_upwards [htrace, Lp.coeFn_zero ℝ 2 (volume.restrict B)] with y hy hz
  rw [hy, hz]
  change f 0 * _ = 0
  rw [hc0, zero_mul]

def separatedMixedVector (hA : 0 < A) (ho : IsOpen B) (hb : Bornology.IsBounded B)
    (hc : Convex ℝ B) (hn : B.Nonempty) (WI : Weight (Interval.domain A))
    (WB : Weight B) [IsProbabilityMeasure WI.measure] [IsProbabilityMeasure WB.measure]
    (hf : ContinuousOn f (Icc 0 A)) (hg : ContinuousOn g (Icc 0 A))
    (hderiv : ∀ t ∈ Ioo 0 A, HasDerivAt f (g t) t) (hd : SmoothGraphDensity WB) (v : graph WB)
    (hc0 : f 0 = 0) : Cylinder.mixedSpace hA ho hb hc hn (productWeight WI WB) :=
  ⟨separatedGraph hA ho hb hc hn WI WB hf hg hderiv hd v,
    separatedGraph_mem_mixed hA ho hb hc hn WI WB hf hg hderiv hd v hc0⟩

theorem separatedMixedVector_scalar (hA : 0 < A) (ho : IsOpen B)
    (hb : Bornology.IsBounded B) (hc : Convex ℝ B) (hn : B.Nonempty)
    (WI : Weight (Interval.domain A)) (WB : Weight B)
    [IsProbabilityMeasure WI.measure] [IsProbabilityMeasure WB.measure]
    (hf : ContinuousOn f (Icc 0 A)) (hg : ContinuousOn g (Icc 0 A))
    (hderiv : ∀ t ∈ Ioo 0 A, HasDerivAt f (g t) t) (hd : SmoothGraphDensity WB) (v : graph WB)
    (hc0 : f 0 = 0) :
    Cylinder.mixedInclusion hA ho hb hc hn (productWeight WI WB)
        (separatedMixedVector hA ho hb hc hn WI WB hf hg hderiv hd v hc0)
      =ᵐ[(productWeight WI WB).measure]
      (fun z => f (Cylinder.axial n z) * scalarMap WB v (Cylinder.transverse n z)) :=
  separatedGraph_scalar hA ho hb hc hn WI WB hf hg hderiv hd v

end HotSpots.ProductCylinderWeight
