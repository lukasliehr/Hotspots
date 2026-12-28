import HotSpots.Core.Normalization.CoreProductDensity
import HotSpots.Core.Normalization.ProductCylinderHeatGradient
import HotSpots.Core.Normalization.IntervalProbabilitySurvival
import HotSpots.Core.Normalization.CylinderChangedHeat
import HotSpots.Heat.Semigroup.NeumannHeatMass

/-! The reference heat of transverse data is the actual interval survival times Gaussian heat. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
open MeasureTheory Set Filter Metric
open scoped NNReal
namespace HotSpots.CoreProduct
open Cylinder WeightedSobolev ProductCylinderWeight
variable {n : ℕ} {A R : ℝ} (hA : 0 < A) (ε : ℝ) (hn : 0 < n) (hR : 0 < R)

def transverseDatum (g : ScalarL2 (GaussianBall.weight n hn hR)) : ScalarL2 (weight hA ε hn hR) :=
  separated (intervalWeight hA 2 ε) (GaussianBall.weight n hn hR)
    (FiniteMean.oneL2 (intervalWeight hA 2 ε).measure) g

def oneDatum : ScalarL2 (weight hA ε hn hR) :=
  transverseDatum hA ε hn hR (FiniteMean.oneL2 (GaussianBall.weight n hn hR).measure)

theorem transverseDatum_ae (g : ScalarL2 (GaussianBall.weight n hn hR)) :
    transverseDatum hA ε hn hR g =ᵐ[(weight hA ε hn hR).measure] (fun z => g (transverse n z)) := by
  let WI := intervalWeight hA 2 ε
  let WB := GaussianBall.weight n hn hR
  have hi := ((measurePreserving_fst (μ := WI.measure) (ν := WB.measure)).comp
    (coordinate_weighted WI WB)).quasiMeasurePreserving.ae (FiniteMean.oneL2_ae WI.measure)
  filter_upwards [separated_ae WI WB (FiniteMean.oneL2 WI.measure) g, hi] with z hz hi
  change FiniteMean.oneL2 WI.measure (ProductCylinderWeight.coordinate n z).1 = 1 at hi
  rw [hi, one_mul] at hz
  exact hz

theorem heat_transverseDatum_ae (g : ScalarL2 (GaussianBall.weight n hn hR))
    (t : ℝ≥0) (ht : 0 < t) :
    mixedHeat hA isOpen_ball isBounded_ball (convex_ball _ _) (nonempty_ball.mpr hR)
      (weight hA ε hn hR) t (transverseDatum hA ε hn hR g) =ᵐ[(weight hA ε hn hR).measure]
    (fun z => Interval.survivalValue hA (intervalWeight hA 2 ε) t ht (axial n z) *
      neumannHeat (GaussianBall.weight n hn hR) hn isOpen_ball isBounded_ball (convex_ball _ _)
        (nonempty_ball.mpr hR) t g (transverse n z)) := by
  let WI := intervalWeight hA 2 ε
  let WB := GaussianBall.weight n hn hR
  let hd := smoothGraphDensity_convex WB isOpen_ball isBounded_ball (convex_ball _ _) (nonempty_ball.mpr hR)
  have he := mixedHeat_separated WB hA isOpen_ball isBounded_ball (convex_ball _ _) (nonempty_ball.mpr hR)
    hn hd t (FiniteMean.oneL2 WI.measure) g
  change mixedHeat hA isOpen_ball isBounded_ball (convex_ball _ _) (nonempty_ball.mpr hR)
    (weight hA ε hn hR) t (transverseDatum hA ε hn hR g) = _ at he
  rw [he]
  have hi := ((measurePreserving_fst (μ := WI.measure) (ν := WB.measure)).comp
    (coordinate_weighted WI WB)).quasiMeasurePreserving.ae_eq
    (IntervalPerturbation.probability_survival_ae hA 2 ε t ht)
  filter_upwards [separated_ae WI WB _ _, hi] with z hz hi
  simp only [Function.comp_apply, ProductCylinderWeight.coordinate_apply, RealLine.coordinate_point] at hi
  rw [hz]
  simp only [ProductCylinderWeight.coordinate_apply]
  rw [hi]
  rfl

theorem heat_oneDatum_ae (t : ℝ≥0) (ht : 0 < t) :
    mixedHeat hA isOpen_ball isBounded_ball (convex_ball _ _) (nonempty_ball.mpr hR)
      (weight hA ε hn hR) t (oneDatum hA ε hn hR) =ᵐ[(weight hA ε hn hR).measure]
      (fun z => Interval.survivalValue hA (intervalWeight hA 2 ε) t ht (axial n z)) := by
  let WI := intervalWeight hA 2 ε
  let WB := GaussianBall.weight n hn hR
  letI : IsFiniteMeasure (volume.restrict (ball (0 : Space n) R)) :=
    ⟨by simpa using (isBounded_ball (x := (0 : Space n)) (r := R)).measure_lt_top (μ := volume)⟩
  have he := heat_transverseDatum_ae hA ε hn hR (FiniteMean.oneL2 WB.measure) t ht
  rw [neumannHeat_one] at he
  have hi := (transverse_weighted WI WB).quasiMeasurePreserving.ae (FiniteMean.oneL2_ae WB.measure)
  filter_upwards [he, hi] with z hz hi
  change FiniteMean.oneL2 WB.measure (transverse n z) = 1 at hi
  rwa [hi, mul_one] at hz

theorem changedHeat_oneDatum_ae (W : Weight (domain A (ball (0 : Space n) R))) {t : ℝ} (ht : 0 < t) :
    scalarMap W (changedHeatLift hA isOpen_ball isBounded_ball (convex_ball _ _) (nonempty_ball.mpr hR)
      (weight hA ε hn hR) W (oneDatum hA ε hn hR) t).val =ᵐ[W.measure]
      (fun z => Interval.survivalValue hA (intervalWeight hA 2 ε) t.toNNReal (Real.toNNReal_pos.mpr ht) (axial n z)) := by
  rw [changedHeatLift_scalar hA isOpen_ball isBounded_ball (convex_ball _ _) (nonempty_ball.mpr hR) _ W _ ht]
  exact ((weight hA ε hn hR).changeL2_ae W _).trans
    (W.ae_iff.mpr ((weight hA ε hn hR).ae_iff.mp (heat_oneDatum_ae hA ε hn hR _ (Real.toNNReal_pos.mpr ht))))

end HotSpots.CoreProduct
