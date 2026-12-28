import HotSpots.Core.Normalization.CoreProductHeatDefect
import HotSpots.Core.Normalization.CylinderHeatCorrection
import HotSpots.Core.Normalization.NeumannHeatLiftConstants

/-! An explicit correction bounds the actual core heat of transverse data. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
open MeasureTheory Set Filter Metric
open scoped Topology NNReal
namespace HotSpots.CoreProduct
open Cylinder WeightedSobolev ProductCylinderWeight

def heatCorrection (A K L t : ℝ) : ℝ := A * K * L / 2 * (1 - Real.exp (-2 * t))

theorem heatCorrection_bounds {A K L t : ℝ} (hA : 0 ≤ A) (hK : 0 ≤ K) (hL : 0 ≤ L) (ht : 0 ≤ t) :
    heatCorrection A K L t ∈ Icc 0 (A * K * L / 2) := by
  have hc : 0 ≤ A * K * L / 2 := by positivity
  have he : Real.exp (-2 * t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  constructor
  · exact mul_nonneg hc (sub_nonneg.mpr he)
  · exact (mul_le_mul_of_nonneg_left (show 1 - Real.exp (-2 * t) ≤ 1 by linarith [Real.exp_pos (-2 * t)]) hc).trans_eq (mul_one _)

theorem heatCorrection_hasDerivAt (A K L t : ℝ) :
    HasDerivAt (heatCorrection A K L) (A * K * L * Real.exp (-2 * t)) t := by
  have hh := (((hasDerivAt_id t).const_mul (-2)).exp.const_sub 1).const_mul (A * K * L / 2)
  convert hh using 1 <;> first | rfl | (ring <;> rfl)

theorem heat_transverse_comparison_of_gradient {n : ℕ} {A R K L : ℝ}
    (hA : 0 < A) (ε : ℝ) (hn : 0 < n) (hR : 0 < R)
    (W : Weight (domain A (ball (0 : Space n) R))) {a : Space n → ℝ} (ha : ContDiff ℝ 1 a)
    (hw : (fun z => (W.density z : ℝ)) =ᵐ[volume.restrict (domain A (ball 0 R))]
      ConditionalKernel.jointDensity ε a)
    (hK0 : 0 ≤ K) (hL0 : 0 ≤ L) (hbase : ∀ y ∈ ball (0 : Space n) R, 2 ≤ a y)
    (hK : ∀ y ∈ ball (0 : Space n) R, ‖gradient a y‖ ≤ K)
    (f : ScalarL2 (GaussianBall.weight n hn hR))
    (hf : ∀ᵐ y ∂(GaussianBall.weight n hn hR).measure, 0 ≤ f y)
    (hG : ∀ t : ℝ, ∀ ht : 0 < t, ∀ᵐ y ∂(GaussianBall.weight n hn hR).measure,
      ‖gradientMap (GaussianBall.weight n hn hR)
        (neumannHeatLift (GaussianBall.weight n hn hR) hn isOpen_ball isBounded_ball (convex_ball _ _)
          (nonempty_ball.mpr hR) t.toNNReal (Real.toNNReal_pos.mpr ht) f) y‖ ≤ L * Real.exp (-2 * t))
    {t : ℝ} (ht : 0 < t) :
    ∀ᵐ z ∂W.measure,
      mixedHeat hA isOpen_ball isBounded_ball (convex_ball _ _) (nonempty_ball.mpr hR) W t.toNNReal
        ((weight hA ε hn hR).changeL2 W (transverseDatum hA ε hn hR f)) z ≤
      Interval.survivalValue hA (intervalWeight hA 2 ε) t.toNNReal (Real.toNNReal_pos.mpr ht) (axial n z) *
        (neumannHeat (GaussianBall.weight n hn hR) hn isOpen_ball isBounded_ball (convex_ball _ _)
          (nonempty_ball.mpr hR) t.toNNReal f (transverse n z) + heatCorrection A K L t) := by
  let V := weight hA ε hn hR
  let WB := GaussianBall.weight n hn hR
  let f₀ := transverseDatum hA ε hn hR f
  let h₀ := oneDatum hA ε hn hR
  letI : IsFiniteMeasure (volume.restrict (ball (0 : Space n) R)) :=
    ⟨by simpa using (isBounded_ball (x := (0 : Space n)) (r := R)).measure_lt_top (μ := volume)⟩
  have hfweak : ∀ r, 0 < r → ∀ v : mixedSpace hA isOpen_ball isBounded_ball (convex_ball _ _) (nonempty_ball.mpr hR) W,
      (∀ᵐ z ∂W.measure, 0 ≤ scalarMap W v.val z) →
      -((A * K * L * Real.exp (-2 * r)) * inner ℝ
        (scalarMap W (changedHeatLift hA isOpen_ball isBounded_ball (convex_ball _ _) (nonempty_ball.mpr hR) V W h₀ r).val)
        (scalarMap W v.val)) ≤
      inner ℝ (changedHeatDerivative hA isOpen_ball isBounded_ball (convex_ball _ _) (nonempty_ball.mpr hR) V W f₀ r)
        (scalarMap W v.val) +
      energy W (changedHeatLift hA isOpen_ball isBounded_ball (convex_ball _ _) (nonempty_ball.mpr hR) V W f₀ r).val v.val := by
    intro r hr v hv
    have hh := changedHeat_defect_lower hA ε hn hR W ha hbase hK f hf hr (hG r hr) hw v hv
    simpa only [mul_assoc] using hh
  have hhweak : ∀ r, 0 < r → ∀ v : mixedSpace hA isOpen_ball isBounded_ball (convex_ball _ _) (nonempty_ball.mpr hR) W,
      (∀ᵐ z ∂W.measure, 0 ≤ scalarMap W v.val z) →
      0 ≤ inner ℝ (changedHeatDerivative hA isOpen_ball isBounded_ball (convex_ball _ _) (nonempty_ball.mpr hR) V W h₀ r)
        (scalarMap W v.val) +
      energy W (changedHeatLift hA isOpen_ball isBounded_ball (convex_ball _ _) (nonempty_ball.mpr hR) V W h₀ r).val v.val := by
    intro r hr v hv
    have hgrad : ∀ᵐ y ∂WB.measure,
        ‖gradientMap WB (neumannHeatLift WB hn isOpen_ball isBounded_ball (convex_ball _ _) (nonempty_ball.mpr hR)
          r.toNNReal (Real.toNNReal_pos.mpr hr) (FiniteMean.oneL2 WB.measure)) y‖ ≤ 0 := by
      rw [neumannHeatLift_one, constantOne_gradient]
      filter_upwards [Lp.coeFn_zero (Space n) 2 WB.measure] with y hy
      rw [hy, Pi.zero_apply, norm_zero]
    have hnonneg : ∀ᵐ y ∂WB.measure, 0 ≤ FiniteMean.oneL2 WB.measure y :=
      (FiniteMean.oneL2_ae WB.measure).mono fun y hy => by rw [hy]; norm_num
    have hh := changedHeat_defect_lower hA ε hn hR W ha hbase hK (FiniteMean.oneL2 WB.measure) hnonneg hr hgrad hw v hv
    simpa only [h₀, oneDatum, V, WB, mul_zero, zero_mul, neg_zero] using hh
  have hh := mixedHeat_le_corrected_reference hA isOpen_ball isBounded_ball (convex_ball _ _) (nonempty_ball.mpr hR)
    V W f₀ h₀ (heatCorrection A K L) (fun r => A * K * L * Real.exp (-2 * r))
    (fun r hr => (heatCorrection_bounds hA.le hK0 hL0 hr.le).1)
    (fun r _ => heatCorrection_hasDerivAt A K L r)
    (heatCorrection_hasDerivAt A K L 0).continuousAt (by simp [heatCorrection]) hfweak hhweak ht
  have heF := W.ae_iff.mpr (V.ae_iff.mp (heat_transverseDatum_ae hA ε hn hR f _ (Real.toNNReal_pos.mpr ht)))
  have heH := W.ae_iff.mpr (V.ae_iff.mp (heat_oneDatum_ae hA ε hn hR _ (Real.toNNReal_pos.mpr ht)))
  filter_upwards [hh, V.changeL2_ae W (mixedHeat hA isOpen_ball isBounded_ball (convex_ball _ _) (nonempty_ball.mpr hR) V t.toNNReal f₀),
    V.changeL2_ae W (mixedHeat hA isOpen_ball isBounded_ball (convex_ball _ _) (nonempty_ball.mpr hR) V t.toNNReal h₀), heF, heH]
    with z hz hcF hcH heF heH
  rw [hcF, hcH, heF, heH] at hz
  exact hz.trans_eq (by ring)

end HotSpots.CoreProduct
