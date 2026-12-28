import HotSpots.Core.Normalization.CoreProductSurvivalGradient
import HotSpots.Core.Normalization.CoreProductHeatDrift
import HotSpots.Core.Normalization.CoreProductDriftLower

/-! The reference heat's weak defect in the core weight is controlled by its transverse gradient. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
open MeasureTheory Set Filter Metric
open scoped NNReal
namespace HotSpots.CoreProduct
open Cylinder WeightedSobolev ProductCylinderWeight
variable {n : ℕ} {A R : ℝ} (hA : 0 < A) (ε : ℝ) (hn : 0 < n) (hR : 0 < R)
  (W : Weight (domain A (ball (0 : Space n) R))) {a : Space n → ℝ} (ha : ContDiff ℝ 1 a)
  {K : ℝ} (hbase : ∀ y ∈ ball (0 : Space n) R, 2 ≤ a y)
  (hK : ∀ y ∈ ball (0 : Space n) R, ‖gradient a y‖ ≤ K)
  (f : ScalarL2 (GaussianBall.weight n hn hR))
  (hf : ∀ᵐ y ∂(GaussianBall.weight n hn hR).measure, 0 ≤ f y)
  {t L : ℝ} (ht : 0 < t)
  (hG : ∀ᵐ y ∂(GaussianBall.weight n hn hR).measure,
    ‖gradientMap (GaussianBall.weight n hn hR)
      (neumannHeatLift (GaussianBall.weight n hn hR) hn isOpen_ball isBounded_ball (convex_ball _ _)
        (nonempty_ball.mpr hR) t.toNNReal (Real.toNNReal_pos.mpr ht) f) y‖ ≤ L)

include ha hbase hK hf ht hG

theorem changedHeat_drift_lower :
    ∀ᵐ z ∂W.measure,
      -(A * K * L * Interval.survivalValue hA (intervalWeight hA 2 ε) t.toNNReal (Real.toNNReal_pos.mpr ht) (axial n z)) ≤
      inner ℝ (gradientMap W (changedHeatLift hA isOpen_ball isBounded_ball (convex_ball _ _)
        (nonempty_ball.mpr hR) (weight hA ε hn hR) W (transverseDatum hA ε hn hR f) t).val z)
        (gradient (logarithmicRatio a) z) := by
  let V := weight hA ε hn hR
  let WI := intervalWeight hA 2 ε
  let WB := GaussianBall.weight n hn hR
  let u := heatCurveLift hA isOpen_ball isBounded_ball (convex_ball _ _) (nonempty_ball.mpr hR)
    V (transverseDatum hA ε hn hR f) t
  obtain ⟨q, hq, hu⟩ := heat_transverseDatum_gradient hA ε hn hR f ht
  have hQg := neumannHeat_nonnegative WB hn isOpen_ball isBounded_ball (convex_ball _ _) (nonempty_ball.mpr hR) t.toNNReal f hf
  have hm := transverse_weighted WI WB
  have hgrad := W.ae_iff.mpr (V.ae_iff.mp (hm.quasiMeasurePreserving.ae hG))
  have hpos := W.ae_iff.mpr (V.ae_iff.mp (hm.quasiMeasurePreserving.ae hQg))
  have he := W.ae_iff.mpr (V.ae_iff.mp hu)
  filter_upwards [changeWeight_gradient_ae V W u.val, he, hgrad, hpos,
    W.ae_iff.mpr (ae_restrict_mem (domain_open isOpen_ball).measurableSet)] with z hc hg hGz hQz hz
  change gradientMap V u.val z = _ at hg
  change ‖gradientMap WB (neumannHeatLift WB hn isOpen_ball isBounded_ball (convex_ball _ _)
    (nonempty_ball.mpr hR) t.toNNReal (Real.toNNReal_pos.mpr ht) f) (transverse n z)‖ ≤ L at hGz
  change 0 ≤ neumannHeat WB hn isOpen_ball isBounded_ball (convex_ball _ _) (nonempty_ball.mpr hR)
    t.toNNReal f (transverse n z) at hQz
  change -(A * K * L * _) ≤ inner ℝ (gradientMap W (changeWeight V W u.val) z) _
  rw [hc, hg]
  have hs := (Interval.survivalValue_bounds hA WI t.toNNReal (Real.toNNReal_pos.mpr ht) (Ioo_subset_Icc_self hz.1)).1
  have hh := separated_drift_lower (ha.differentiable (by simp)).differentiableAt
    (Ioo_subset_Icc_self hz.1) (hbase _ hz.2) (hK _ hz.2) hs hQz (hq _ (Ioo_subset_Icc_self hz.1)) hGz
  convert hh using 1 <;> first | rfl | (ring <;> rfl)

theorem changedHeat_defect_lower
    (hw : (fun z => (W.density z : ℝ)) =ᵐ[volume.restrict (domain A (ball 0 R))]
      ConditionalKernel.jointDensity ε a)
    (v : mixedSpace hA isOpen_ball isBounded_ball (convex_ball _ _) (nonempty_ball.mpr hR) W)
    (hv : ∀ᵐ z ∂W.measure, 0 ≤ scalarMap W v.val z) :
    -(A * K * L * inner ℝ (scalarMap W (changedHeatLift hA isOpen_ball isBounded_ball (convex_ball _ _)
      (nonempty_ball.mpr hR) (weight hA ε hn hR) W (oneDatum hA ε hn hR) t).val) (scalarMap W v.val)) ≤
      inner ℝ (changedHeatDerivative hA isOpen_ball isBounded_ball (convex_ball _ _) (nonempty_ball.mpr hR)
        (weight hA ε hn hR) W (transverseDatum hA ε hn hR f) t) (scalarMap W v.val) +
      energy W (changedHeatLift hA isOpen_ball isBounded_ball (convex_ball _ _) (nonempty_ball.mpr hR)
        (weight hA ε hn hR) W (transverseDatum hA ε hn hR f) t).val v.val := by
  let u := changedHeatLift hA isOpen_ball isBounded_ball (convex_ball _ _) (nonempty_ball.mpr hR)
    (weight hA ε hn hR) W (transverseDatum hA ε hn hR f) t
  let s := scalarMap W (changedHeatLift hA isOpen_ball isBounded_ball (convex_ball _ _) (nonempty_ball.mpr hR)
    (weight hA ε hn hR) W (oneDatum hA ε hn hR) t).val
  have hi := integral_mono_ae
    (((Lp.memLp s).integrable_mul (Lp.memLp (scalarMap W v.val))).const_mul (-(A * K * L)))
    ((logarithmicDrift_memLp W ha u.val).integrable_mul (Lp.memLp (scalarMap W v.val)))
    (by
      filter_upwards [changedHeat_drift_lower hA ε hn hR W ha hbase hK f hf ht hG,
        changedHeat_oneDatum_ae hA ε hn hR W ht, hv] with z hz hs hv
      change -(A * K * L) * (s z * scalarMap W v.val z) ≤ _
      have hh := mul_le_mul_of_nonneg_right hz hv
      change s z = _ at hs
      rw [← hs] at hh
      change -(A * K * L * s z) * scalarMap W v.val z ≤
        inner ℝ (gradientMap W u.val z) (gradient (logarithmicRatio a) z) * scalarMap W v.val z at hh
      simpa only [neg_mul, mul_assoc, Pi.mul_apply] using hh)
  rw [integral_const_mul] at hi
  simp only [Pi.mul_apply] at hi
  rw [← scalar_inner_integral W s (scalarMap W v.val)] at hi
  rw [changedHeat_weak hA ε hn hR W ha hw _ ht v]
  change -(A * K * L * inner ℝ s (scalarMap W v.val)) ≤
    ∫ z, inner ℝ (gradientMap W u.val z) (gradient (logarithmicRatio a) z) * scalarMap W v.val z ∂W.measure
  simpa only [neg_mul] using hi

end HotSpots.CoreProduct
