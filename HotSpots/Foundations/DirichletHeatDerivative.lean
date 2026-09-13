import HotSpots.Foundations.DirichletHeatIntegral
import HotSpots.Foundations.FormHeatJetNonnegative

/-! Positive-time differentiation and actual weak testing of the Dirichlet
heat curve, with its strong initial value. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
open MeasureTheory Set Filter
open scoped Topology NNReal
namespace HotSpots.Dirichlet
open WeightedSobolev
variable {d : ℕ} {D : Set (Space d)} (W : Weight D) (hd : 0 < d)
  (ho : IsOpen D) (hb : Bornology.IsBounded D) (hc : Convex ℝ D) (hn : D.Nonempty)

def heatCurve (f : ScalarL2 (d := d) (K := D) W) (t : ℝ) : ScalarL2 (d := d) (K := D) W := heat W hd ho hb hc hn t.toNNReal f

def heatCurveDerivative (f : ScalarL2 (d := d) (K := D) W) (t : ℝ) : ScalarL2 (d := d) (K := D) W :=
  Spectral.l2HeatJet (spectrum W hd ho hb hc hn).basis
    (value W hd ho hb hc hn) 1 t f

def heatCurveLift (f : ScalarL2 (d := d) (K := D) W) (t : ℝ) : space (d := d) (D := D) W :=
  Variational.heatJetLift (V := space (d := d) (D := D) W) (H := ScalarL2 (d := d) (K := D) W)
    (inclusion (d := d) (D := D) W) (spectrum W hd ho hb hc hn) 0 t f

theorem heatCurve_eq_jet (f : ScalarL2 (d := d) (K := D) W) {t : ℝ} (ht : 0 < t) :
    heatCurve W hd ho hb hc hn f t = Spectral.l2HeatJet (spectrum W hd ho hb hc hn).basis
      (value W hd ho hb hc hn) 0 t f := by
  symm
  have hh := Spectral.l2HeatJet_zero (spectrum W hd ho hb hc hn).basis
    (value W hd ho hb hc hn) (value_nonnegative W hd ho hb hc hn) ht f
  have he : (⟨t, ht.le⟩ : ℝ≥0) = t.toNNReal := by
    ext
    simp only [Real.toNNReal_of_nonneg ht.le]
    rfl
  rw [he] at hh
  exact hh

theorem heatCurve_hasDerivAt (f : ScalarL2 (d := d) (K := D) W) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (heatCurve W hd ho hb hc hn f) (heatCurveDerivative W hd ho hb hc hn f t) t := by
  have hh := Spectral.l2HeatJet_deriv (spectrum W hd ho hb hc hn).basis
    (value W hd ho hb hc hn)
    (value_nonnegative W hd ho hb hc hn) 0 ht f
  apply hh.congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds ht] with r hr
  exact heatCurve_eq_jet W hd ho hb hc hn f hr

theorem heatCurveLift_scalar (f : ScalarL2 (d := d) (K := D) W) {t : ℝ} (ht : 0 < t) :
    scalarMap (d := d) (K := D) W (heatCurveLift W hd ho hb hc hn f t).val = heatCurve W hd ho hb hc hn f t := by
  rw [heatCurve_eq_jet W hd ho hb hc hn f ht]
  exact Variational.heatJetLift_scalar_of_nonnegative (V := space (d := d) (D := D) W) (H := ScalarL2 (d := d) (K := D) W)
    (J := inclusion (d := d) (D := D) W) (s := spectrum W hd ho hb hc hn)
    (hμ := by intro i; exact value_nonnegative W hd ho hb hc hn i) 0 ht f

theorem heatCurveDerivative_weak (f : ScalarL2 (d := d) (K := D) W) {t : ℝ} (ht : 0 < t) (v : space (d := d) (D := D) W) :
    inner ℝ (heatCurveDerivative W hd ho hb hc hn f t) (scalarMap (d := d) (K := D) W v.val) =
      -energy W (heatCurveLift W hd ho hb hc hn f t).val v.val := by
  have hh := Variational.heatJetLift_weak_of_nonnegative (V := space (d := d) (D := D) W) (H := ScalarL2 (d := d) (K := D) W)
    (J := inclusion (d := d) (D := D) W) (s := spectrum W hd ho hb hc hn)
    (hμ := by intro i; exact value_nonnegative W hd ho hb hc hn i) 0 ht f v
  change Variational.energy (subspaceScalarMap W (space (d := d) (D := D) W))
    (heatCurveLift W hd ho hb hc hn f t) v =
      -inner ℝ (heatCurveDerivative W hd ho hb hc hn f t) (scalarMap (d := d) (K := D) W v.val) at hh
  rw [subspace_variational_energy W (space (d := d) (D := D) W)] at hh
  linarith

theorem heatCurve_tendsto_initial (f : ScalarL2 (d := d) (K := D) W) :
    Tendsto (heatCurve W hd ho hb hc hn f) (𝓝[>] 0) (𝓝 f) := by
  change Tendsto (fun t : ℝ => heat W hd ho hb hc hn t.toNNReal f) (𝓝[>] 0) (𝓝 f)
  have hh := ((heat_continuous W hd ho hb hc hn f).comp continuous_real_toNNReal).tendsto 0
  simpa only [Function.comp_def, heatCurve, Real.toNNReal_zero, heat_zero, ContinuousLinearMap.id_apply] using
    hh.mono_left nhdsWithin_le_nhds

end HotSpots.Dirichlet
