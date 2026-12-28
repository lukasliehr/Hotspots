import HotSpots.Barrel.RadialSpectrum.BarrelPhysicalMeanLipschitz
import HotSpots.Barrel.RadialSpectrum.BarrelRadialMoments
import HotSpots.Barrel.RadialSpectrum.BarrelProfileRepresentatives

/-! Pointwise outer profiles and their exact beta averages for a global
Lipschitz barrel representative.  The endpoint-to-average error contains the
sharp first deficit moment `1 / (p + 1)`. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter Metric
open scoped Topology NNReal ENNReal

namespace HotSpots.Barrel

def continuousOuterProfile {k p : ℕ} (F : Space (k + p) → ℝ)
    (R : Space k → ℝ) (x : Space k) : ℝ :=
  physicalMean F (x, R x)

def continuousRadialAverage {k : ℕ} (p : ℕ) (F : Space (k + p) → ℝ)
    (R : Space k → ℝ) (x : Space k) : ℝ :=
  ∫ s, physicalMean F (x, R x * s) ∂beta p

theorem radius_graph_lipschitzOn_one {k : ℕ} {D : Set (Space k)}
    {R : Space k → ℝ} {a : ℝ≥0} (ha : (a : ℝ) ≤ 1)
    (hR : LipschitzOnWith a R D) :
    LipschitzOnWith 1 (fun x => (x, R x)) D := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  rw [Prod.dist_eq, NNReal.coe_one, one_mul, max_le_iff]
  exact ⟨le_rfl, (hR.dist_le_mul x hx y hy).trans
    (mul_le_of_le_one_left (dist_nonneg) ha)⟩

theorem scaled_radius_graph_lipschitzOn_one {k : ℕ} {D : Set (Space k)}
    {R : Space k → ℝ} {a : ℝ≥0} (ha : (a : ℝ) ≤ 1)
    (hR : LipschitzOnWith a R D) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    LipschitzOnWith 1 (fun x => (x, R x * s)) D := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  rw [Prod.dist_eq, NNReal.coe_one, one_mul, max_le_iff]
  refine ⟨le_rfl, ?_⟩
  rw [Real.dist_eq, ← sub_mul, abs_mul, abs_of_nonneg hs.1]
  calc
    |R x - R y| * s ≤ ((a : ℝ) * dist x y) * s :=
      mul_le_mul_of_nonneg_right (hR.dist_le_mul x hx y hy) hs.1
    _ ≤ dist x y := by
      calc
        ((a : ℝ) * dist x y) * s ≤ dist x y * s :=
          mul_le_mul_of_nonneg_right
            (mul_le_of_le_one_left dist_nonneg ha) hs.1
        _ ≤ dist x y * 1 := mul_le_mul_of_nonneg_left hs.2 dist_nonneg
        _ = dist x y := mul_one _

theorem continuousOuterProfile_lipschitzOn {k p : ℕ} (hp : 0 < p)
    {D : Set (Space k)} {R : Space k → ℝ} {a L : ℝ≥0}
    (ha : (a : ℝ) ≤ 1) (hR : LipschitzOnWith a R D)
    {F : Space (k + p) → ℝ} (hF : LipschitzWith L F) :
    LipschitzOnWith (L * 2) (continuousOuterProfile F R) D := by
  change LipschitzOnWith (L * 2) (fun x => physicalMean F (x, R x)) D
  simpa [Function.comp_def] using
    (physicalMean_lipschitz hp hF).comp_lipschitzOnWith
      (radius_graph_lipschitzOn_one ha hR)

theorem continuousRadialAverage_lipschitzOn {k p : ℕ} (hp : 0 < p)
    {D : Set (Space k)} {R : Space k → ℝ} {a L : ℝ≥0}
    (ha : (a : ℝ) ≤ 1) (hR : LipschitzOnWith a R D)
    {F : Space (k + p) → ℝ} (hF : LipschitzWith L F) :
    LipschitzOnWith (L * 2) (continuousRadialAverage p F R) D := by
  letI : NeZero p := ⟨hp.ne'⟩
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  have hcont (z : Space k) : ContinuousOn
      (fun s : ℝ => physicalMean F (z, R z * s)) (Icc 0 1) :=
    (physicalMean_lipschitz hp hF).continuous.comp_continuousOn
      (by fun_prop : Continuous (fun s : ℝ => (z, R z * s))).continuousOn
  have hix := beta_continuous_integrable hp (hcont x)
  have hiy := beta_continuous_integrable hp (hcont y)
  rw [continuousRadialAverage, continuousRadialAverage, Real.dist_eq,
    ← integral_sub hix hiy]
  have hbound : ∀ᵐ s ∂beta p,
      ‖physicalMean F (x, R x * s) - physicalMean F (y, R y * s)‖ ≤
        ((L * 2 : ℝ≥0) : ℝ) * dist x y := by
    filter_upwards [beta_ae_unit hp] with s hs
    simpa [dist_eq_norm, Function.comp_def] using
      ((physicalMean_lipschitz hp hF).comp_lipschitzOnWith
        (scaled_radius_graph_lipschitzOn_one ha hR ⟨hs.1.le, hs.2.le⟩)).dist_le_mul
          x hx y hy
  simpa only [Real.norm_eq_abs, measureReal_def, measure_univ,
    ENNReal.toReal_one, mul_one] using
      norm_integral_le_of_norm_le_const (μ := beta p) hbound

theorem continuous_trace_average_error {k p : ℕ} (hp : 0 < p)
    {D : Set (Space k)} {R : Space k → ℝ} {C L : ℝ≥0}
    (hRpos : ∀ x ∈ D, 0 ≤ R x) (hRbound : ∀ x ∈ D, R x ≤ C)
    {F : Space (k + p) → ℝ} (hF : LipschitzWith L F) {x : Space k} (hx : x ∈ D) :
    |continuousOuterProfile F R x - continuousRadialAverage p F R x| ≤
      ((L * 2 : ℝ≥0) : ℝ) * (C : ℝ) / ((p : ℝ) + 1) := by
  letI : NeZero p := ⟨hp.ne'⟩
  have hcont : ContinuousOn (fun s : ℝ => physicalMean F (x, R x * s)) (Icc 0 1) :=
    (physicalMean_lipschitz hp hF).continuous.comp_continuousOn
      (by fun_prop : Continuous (fun s : ℝ => (x, R x * s))).continuousOn
  have hi := beta_continuous_integrable hp hcont
  have hone : Integrable (fun _ : ℝ => continuousOuterProfile F R x) (beta p) :=
    integrable_const _
  have heq : continuousOuterProfile F R x - continuousRadialAverage p F R x =
      ∫ s, continuousOuterProfile F R x - physicalMean F (x, R x * s) ∂beta p := by
    rw [continuousRadialAverage, integral_sub hone hi, integral_const]
    simp
  rw [heq]
  calc
    |∫ s, continuousOuterProfile F R x - physicalMean F (x, R x * s) ∂beta p| ≤
        ∫ s, |continuousOuterProfile F R x - physicalMean F (x, R x * s)| ∂beta p :=
      abs_integral_le_integral_abs
    _ ≤ ∫ s, (((L * 2 : ℝ≥0) : ℝ) * (C : ℝ)) * (1 - s) ∂beta p := by
      apply integral_mono_ae (hone.sub hi).norm
        ((beta_continuous_integrable hp
          (continuousOn_const.sub continuousOn_id)).const_mul _)
      filter_upwards [beta_ae_unit hp] with s hs
      have hdist := (physicalMean_lipschitz hp hF).dist_le_mul
        (x, R x) (x, R x * s)
      have hr0 := hRpos x hx
      have hs0 : 0 ≤ 1 - s := sub_nonneg.mpr hs.2.le
      have hprod : dist (x, R x) (x, R x * s) = R x * (1 - s) := by
        rw [dist_prod_same_left, Real.dist_eq,
          show R x - R x * s = R x * (1 - s) by ring, abs_mul,
          abs_of_nonneg hr0, abs_of_nonneg hs0]
      rw [hprod] at hdist
      exact hdist.trans (by
        change ((L * 2 : ℝ≥0) : ℝ) * (R x * (1 - s)) ≤
          (((L * 2 : ℝ≥0) : ℝ) * (C : ℝ)) * (1 - s)
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hRbound x hx)
            (show 0 ≤ ((L * 2 : ℝ≥0) : ℝ) from NNReal.zero_le_coe)) hs0)
    _ = ((L * 2 : ℝ≥0) : ℝ) * (C : ℝ) / ((p : ℝ) + 1) := by
      rw [integral_const_mul, beta_deficit_moment hp]
      ring

end HotSpots.Barrel
