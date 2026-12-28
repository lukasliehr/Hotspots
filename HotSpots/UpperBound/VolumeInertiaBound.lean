import HotSpots.Core.Interval.SpectralVariance
import HotSpots.Spectrum.Forms.ConvexNeumannSpectrum
import HotSpots.Sobolev.Approximation.BoundedGradientRepresentative
import HotSpots.Gaussian.UniformBallPolar
import HotSpots.Gaussian.PolarIntegration
import HotSpots.Regularity.SmoothHeat.ClassicalH1Gradient
import HotSpots.Sobolev.Approximation.AffineMeasure
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! The equal-volume inertia estimate and the resulting upper bound for the
actual first Neumann spectral value. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Metric Function
open scoped ENNReal BigOperators Gradient

namespace HotSpots.VolumeInertia

def normSqOnBall (d : ℕ) (R : ℝ) (x : Space d) : ℝ :=
  (ball (0 : Space d) R).indicator (fun y => ‖y‖ ^ 2) x

theorem normSq_integrableOn_ball (d : ℕ) (R : ℝ) :
    IntegrableOn (fun x : Space d => ‖x‖ ^ 2) (ball 0 R) volume := by
  letI : IsFiniteMeasure (volume.restrict (ball (0 : Space d) R)) :=
    ⟨by simpa using isBounded_ball.measure_lt_top (μ := volume)⟩
  exact (bounded_continuous_memLp isOpen_ball isBounded_ball
    ((continuous_norm.pow 2).continuousOn)).integrable (by norm_num)

theorem normSqOnBall_integrable (d : ℕ) (R : ℝ) :
    Integrable (normSqOnBall d R) volume :=
  (normSq_integrableOn_ball d R).integrable_indicator measurableSet_ball

theorem normSqOnBall_sphere_average {d : ℕ} (hd : 0 < d) {R r : ℝ} (hr : 0 < r) :
    (∫ w : Polar.UnitSphere d, normSqOnBall d R (r • (w : Space d))
      ∂Polar.sphereProbability d) = if r < R then r ^ 2 else 0 := by
  letI : IsProbabilityMeasure (Polar.sphereProbability d) :=
    Polar.sphereProbability_isProbability hd
  by_cases hR : r < R
  · have he : ∀ w : Polar.UnitSphere d,
        normSqOnBall d R (r • (w : Space d)) = r ^ 2 := by
      intro w
      have hmem : r • (w : Space d) ∈ ball (0 : Space d) R := by
        simpa [mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos hr, w.2] using hR
      have hn : ‖(w : Space d)‖ = 1 := by
        simpa [mem_sphere_zero_iff_norm] using w.2
      rw [normSqOnBall, indicator_of_mem hmem, norm_smul, Real.norm_eq_abs,
        abs_of_pos hr, hn, mul_one]
    simp_rw [he]
    simp [hR]
  · have he : ∀ w : Polar.UnitSphere d,
        normSqOnBall d R (r • (w : Space d)) = 0 := by
      intro w
      have hmem : r • (w : Space d) ∉ ball (0 : Space d) R := by
        simpa [mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos hr, w.2] using hR
      simp [normSqOnBall, hmem]
    simp_rw [he]
    simp [hR]

theorem origin_ball_inertia {d : ℕ} (hd : 0 < d) {R : ℝ} (hR : 0 < R) :
    (∫ x in ball (0 : Space d) R, ‖x‖ ^ 2) =
      ((d : ℝ) / (d + 2)) * Polar.unitBallVolume d * R ^ (d + 2) := by
  have hp := Polar.polar_integral hd (normSqOnBall_integrable d R)
  rw [← integral_indicator measurableSet_ball]
  change (∫ x, normSqOnBall d R x) = _
  rw [hp]
  have havg : ∀ r ∈ Ioi (0 : ℝ),
      (∫ w : Polar.UnitSphere d, normSqOnBall d R (r • (w : Space d))
        ∂Polar.sphereProbability d) = if r < R then r ^ 2 else 0 :=
    fun r hr => normSqOnBall_sphere_average hd hr
  have hradial :
      (∫ r in Ioi (0 : ℝ), r ^ (d - 1) *
        ∫ w : Polar.UnitSphere d, normSqOnBall d R (r • (w : Space d))
          ∂Polar.sphereProbability d) = R ^ (d + 2) / (d + 2) := by
    apply Eq.trans (setIntegral_congr_fun measurableSet_Ioi fun r hr =>
      congrArg (fun z => r ^ (d - 1) * z) (havg r hr))
    have he : (fun r : ℝ => r ^ (d - 1) * (if r < R then r ^ 2 else 0)) =
        (Iio R).indicator (fun r => r ^ (d + 1)) := by
      funext r
      by_cases hr : r < R
      · have hpow : d - 1 + 2 = d + 1 := by omega
        simp [hr, ← pow_add, hpow]
      · simp [hr]
    rw [he, integral_indicator measurableSet_Iio,
      Measure.restrict_restrict measurableSet_Iio]
    have hs : Iio R ∩ Ioi (0 : ℝ) = Ioo 0 R := by ext r; simp [and_comm]
    rw [hs, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hR.le, integral_pow]
    simp
    ring
  rw [hradial]
  unfold Polar.surfaceMassReal
  field_simp

def centeredNormSqOnBall {d : ℕ} (b : Space d) (R : ℝ) (x : Space d) : ℝ :=
  (ball b R).indicator (fun y => ‖y - b‖ ^ 2) x

theorem centered_ball_inertia {d : ℕ} (hd : 0 < d) (b : Space d) {R : ℝ} (hR : 0 < R) :
    (∫ x in ball b R, ‖x - b‖ ^ 2) =
      ((d : ℝ) / (d + 2)) * Polar.unitBallVolume d * R ^ (d + 2) := by
  rw [← integral_indicator measurableSet_ball]
  change (∫ x, centeredNormSqOnBall b R x) = _
  rw [← integral_add_right_eq_self (centeredNormSqOnBall b R) b]
  have he : (fun x : Space d => centeredNormSqOnBall b R (x + b)) = normSqOnBall d R := by
    funext x
    by_cases hx : x ∈ ball (0 : Space d) R
    · have hxb : x + b ∈ ball b R := by
        simpa [mem_ball, dist_eq_norm, add_sub_cancel_right] using hx
      simp [centeredNormSqOnBall, normSqOnBall, hx, hxb]
    · have hxb : x + b ∉ ball b R := by
        simpa [mem_ball, dist_eq_norm, add_sub_cancel_right] using hx
      simp [centeredNormSqOnBall, normSqOnBall, hx, hxb]
  rw [he]
  have h0 := origin_ball_inertia hd hR
  rw [← integral_indicator measurableSet_ball] at h0
  exact h0

theorem inertia_ge_centered_ball {d : ℕ} {D : Set (Space d)}
    (hD : IsOpen D) (hbD : Bornology.IsBounded D) (b : Space d)
    {R : ℝ} (hR : 0 < R)
    (hvolume : volume D = volume (ball b R)) :
    (∫ x in ball b R, ‖x - b‖ ^ 2) ≤ ∫ x in D, ‖x - b‖ ^ 2 := by
  let A : Set (Space d) := ball b R
  let f : Space d → ℝ := fun x => ‖x - b‖ ^ 2
  have hA : MeasurableSet A := measurableSet_ball
  have hbA : Bornology.IsBounded A := isBounded_ball
  letI : IsFiniteMeasure (volume.restrict D) :=
    ⟨by simpa using hbD.measure_lt_top (μ := volume)⟩
  letI : IsFiniteMeasure (volume.restrict A) :=
    ⟨by simpa using hbA.measure_lt_top (μ := volume)⟩
  have hfD : IntegrableOn f D volume :=
    (bounded_continuous_memLp hD hbD
      (((continuous_norm.comp (continuous_id.sub continuous_const)).pow 2).continuousOn)).integrable
        (by norm_num)
  have hfA : IntegrableOn f A volume :=
    (bounded_continuous_memLp isOpen_ball hbA
      (((continuous_norm.comp (continuous_id.sub continuous_const)).pow 2).continuousOn)).integrable
        (by norm_num)
  have hdiff : volume.real (D \ A) = volume.real (A \ D) := by
    have hDA := measureReal_inter_add_sdiff (μ := volume) (s := D) hA
      (hbD.measure_lt_top (μ := volume)).ne
    have hAD := measureReal_inter_add_sdiff (μ := volume) (s := A) hD.measurableSet
      (hbA.measure_lt_top (μ := volume)).ne
    have hvreal : volume.real D = volume.real A := by
      exact congrArg ENNReal.toReal hvolume
    rw [inter_comm A D] at hAD
    linarith
  have hlower : R ^ 2 * volume.real (D \ A) ≤ ∫ x in D \ A, f x := by
    calc
      _ = ∫ _x in D \ A, R ^ 2 := by
        rw [setIntegral_const, smul_eq_mul]
        ring
      _ ≤ _ := by
        apply setIntegral_mono_on
          (integrableOn_const (measure_ne_top_of_subset sdiff_subset
            (hbD.measure_lt_top (μ := volume)).ne))
          (hfD.mono_set sdiff_subset)
          (hD.measurableSet.diff hA)
        intro x hx
        have hxR : R ≤ ‖x - b‖ := by
          simpa [A, mem_ball, dist_eq_norm] using le_of_not_gt hx.2
        dsimp only [f]
        nlinarith [sq_nonneg ‖x - b‖]
  have hupper : (∫ x in A \ D, f x) ≤ R ^ 2 * volume.real (A \ D) := by
    calc
      _ ≤ ∫ _x in A \ D, R ^ 2 := by
        apply setIntegral_mono_on (hfA.mono_set sdiff_subset)
          (integrableOn_const (measure_ne_top_of_subset sdiff_subset
            (hbA.measure_lt_top (μ := volume)).ne))
          (hA.diff hD.measurableSet)
        intro x hx
        have hxR : ‖x - b‖ ≤ R := (mem_ball.mp hx.1).le
        dsimp only [f]
        nlinarith [sq_nonneg ‖x - b‖, norm_nonneg (x - b), hR.le]
      _ = _ := by
        rw [setIntegral_const, smul_eq_mul]
        ring
  have hDsplit := integral_inter_add_sdiff (μ := volume) (f := f) hA hfD
  have hAsplit := integral_inter_add_sdiff (μ := volume) (f := f) hD.measurableSet hfA
  rw [inter_comm A D] at hAsplit
  change (∫ x in A, f x) ≤ ∫ x in D, f x
  nlinarith [hlower, hupper]

theorem volume_ball_center_eq_ballMass {d : ℕ} (b : Space d) {R : ℝ} (hR : 0 < R) :
    volume (ball b R) = Polar.ballMass d R := by
  rw [Polar.ballMass, Measure.addHaar_ball_of_pos volume b hR,
    Measure.addHaar_ball_of_pos volume (0 : Space d) hR]

def equalVolumeRadius {d : ℕ} (D : Set (Space d)) : ℝ :=
  (volume.real D / Polar.unitBallVolume d) ^ ((d : ℝ)⁻¹)

theorem equalVolumeRadius_pos {d : ℕ} (hd : 0 < d) {D : Set (Space d)}
    (hD : IsOpen D) (hbD : Bornology.IsBounded D) (hnD : D.Nonempty) :
    0 < equalVolumeRadius D := by
  have hV : 0 < volume.real D :=
    ENNReal.toReal_pos (hD.measure_pos volume hnD).ne'
      (hbD.measure_lt_top (μ := volume)).ne
  exact Real.rpow_pos_of_pos (div_pos hV (Polar.unitBallVolume_pos d)) _

theorem equalVolumeRadius_pow {d : ℕ} (hd : 0 < d) {D : Set (Space d)}
    (hD : IsOpen D) (hbD : Bornology.IsBounded D) (hnD : D.Nonempty) :
    equalVolumeRadius D ^ d = volume.real D / Polar.unitBallVolume d := by
  unfold equalVolumeRadius
  apply Real.rpow_inv_natCast_pow
  · exact (div_nonneg (measureReal_nonneg) (Polar.unitBallVolume_pos d).le)
  · omega

theorem equalVolumeRadius_volume {d : ℕ} (hd : 0 < d) {D : Set (Space d)}
    (hD : IsOpen D) (hbD : Bornology.IsBounded D) (hnD : D.Nonempty) (b : Space d) :
    volume D = volume (ball b (equalVolumeRadius D)) := by
  have hR := equalVolumeRadius_pos hd hD hbD hnD
  rw [volume_ball_center_eq_ballMass b hR, Polar.ballMass_eq d hR,
    ← ofReal_measureReal (μ := volume) (s := D) (hbD.measure_lt_top (μ := volume)).ne]
  congr 1
  unfold Polar.ballMassReal
  rw [equalVolumeRadius_pow hd hD hbD hnD]
  field_simp [(Polar.unitBallVolume_pos d).ne']

theorem equalVolumeRadius_unique {d : ℕ} (hd : 0 < d) {D : Set (Space d)}
    (hD : IsOpen D) (hbD : Bornology.IsBounded D) (hnD : D.Nonempty) (b : Space d)
    {r : ℝ} (hr : 0 < r) (hvolume : volume D = volume (ball b r)) :
    r = equalVolumeRadius D := by
  have hR := equalVolumeRadius_pos hd hD hbD hnD
  have heq : r ^ d = equalVolumeRadius D ^ d := by
    have hballs : volume (ball b r) = volume (ball b (equalVolumeRadius D)) := by
      rw [← hvolume, equalVolumeRadius_volume hd hD hbD hnD b]
    rw [volume_ball_center_eq_ballMass b hr, volume_ball_center_eq_ballMass b hR,
      Polar.ballMass_eq d hr, Polar.ballMass_eq d hR] at hballs
    have hreal := congrArg ENNReal.toReal hballs
    simp only [ENNReal.toReal_ofReal (Polar.ballMassReal_pos d hr).le,
      ENNReal.toReal_ofReal (Polar.ballMassReal_pos d hR).le] at hreal
    unfold Polar.ballMassReal at hreal
    exact (mul_left_cancel₀ (Polar.unitBallVolume_pos d).ne' hreal)
  exact (pow_left_strictMonoOn₀ (M₀ := ℝ) (by omega : d ≠ 0)).injOn hr.le hR.le heq

def centroid {d : ℕ} (D : Set (Space d)) : Space d :=
  WithLp.toLp 2 fun i : Fin d =>
    (volume.real D)⁻¹ * ∫ x in D, x i

@[simp] theorem centroid_apply {d : ℕ} (D : Set (Space d)) (i : Fin d) :
    centroid D i = (volume.real D)⁻¹ * ∫ x in D, x i := rfl

theorem centeredCoordinate_gradient {d : ℕ} (D : Set (Space d)) (i : Fin d) (x : Space d) :
    gradient (fun y : Space d => y i - centroid D i) x =
      EuclideanSpace.basisFun (Fin d) ℝ i := by
  apply ext_inner_right ℝ
  intro v
  rw [inner_gradient_left]
  have hp := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d => ℝ) i).hasFDerivAt (x := x)
  change HasFDerivAt (fun y : Space d => y i)
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d => ℝ) i) x at hp
  have hder : HasFDerivAt (fun y : Space d => y i - centroid D i)
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d => ℝ) i) x :=
    hp.sub_const (centroid D i)
  rw [hder.fderiv]
  exact (EuclideanSpace.basisFun_inner (𝕜 := ℝ) (ι := Fin d) v i).symm

theorem centeredCoordinate_mean_zero {d : ℕ} {D : Set (Space d)}
    (hD : IsOpen D) (hbD : Bornology.IsBounded D) (hnD : D.Nonempty) (i : Fin d) :
    (∫ x in D, (x i - centroid D i)) = 0 := by
  letI : IsFiniteMeasure (volume.restrict D) :=
    ⟨by simpa using hbD.measure_lt_top (μ := volume)⟩
  have hV : 0 < volume.real D :=
    ENNReal.toReal_pos (hD.measure_pos volume hnD).ne'
      (hbD.measure_lt_top (μ := volume)).ne
  have hxi : Integrable (fun x : Space d => x i) (volume.restrict D) :=
    (bounded_continuous_memLp hD hbD (by fun_prop :
      ContinuousOn (fun x : Space d => x i) (closure D))).integrable (by norm_num)
  have hc : Integrable (fun _x : Space d => centroid D i) (volume.restrict D) :=
    integrable_const _
  rw [integral_sub hxi hc, integral_const]
  simp only [centroid_apply, measureReal_def, Measure.restrict_apply_univ, smul_eq_mul]
  have hcancel : (volume D).toReal * (volume D).toReal⁻¹ = 1 :=
    mul_inv_cancel₀ hV.ne'
  rw [← mul_assoc, hcancel, one_mul, sub_self]

def firstNeumannValue {d : ℕ} {D : Set (Space d)} (hd : 0 < d)
    (hD : IsOpen D) (hbD : Bornology.IsBounded D) (hcD : Convex ℝ D) (hnD : D.Nonempty) : ℝ :=
  let W := BoundedWeight.one (volume.restrict D)
  Variational.formValue (WeightedSobolev.scalarMap W)
    (WeightedSobolev.convexSpectrum W hd hD hbD hcD hnD) 1

theorem firstNeumann_mul_inertia_le {d : ℕ} (hd : 0 < d) {D : Set (Space d)}
    (hD : IsOpen D) (hbD : Bornology.IsBounded D) (hcD : Convex ℝ D) (hnD : D.Nonempty) :
    firstNeumannValue hd hD hbD hcD hnD *
        (∫ x in D, ‖x - centroid D‖ ^ 2) ≤ (d : ℝ) * volume.real D := by
  letI : IsFiniteMeasure (volume.restrict D) :=
    ⟨by simpa using hbD.measure_lt_top (μ := volume)⟩
  let W := BoundedWeight.one (volume.restrict D)
  let s := WeightedSobolev.convexSpectrum W hd hD hbD hcD hnD
  let mu := Variational.formValue (WeightedSobolev.scalarMap W) s 1
  have hz : Variational.formValue (WeightedSobolev.scalarMap W) s 0 = 0 :=
    WeightedSobolev.convexSpectrum_zero W hd hD hbD hcD hnD
  have hcoord (i : Fin d) :
      mu * (∫ x in D, (x i - centroid D i) ^ 2) ≤ volume.real D := by
    let F : Space d → ℝ := fun x => x i - centroid D i
    have hF : ContDiff ℝ 1 F := by dsimp only [F]; fun_prop
    have hweak := bounded_contDiff_hasH1Gradient hD hbD hF
    have hbound := WeightedSobolev.first_raw_energy_of_integral_zero W hD hcD.isPreconnected
      s hz hweak (by
        simpa only [W, BoundedWeight.one_measure, F] using
          centeredCoordinate_mean_zero hD hbD hnD i)
    simp only [W, BoundedWeight.one_measure] at hbound
    change mu * (∫ x in D, F x ^ 2) ≤ ∫ x in D, ‖gradient F x‖ ^ 2 at hbound
    have hg : ∀ x, gradient F x = EuclideanSpace.basisFun (Fin d) ℝ i := by
      intro x
      exact centeredCoordinate_gradient D i x
    simp_rw [hg] at hbound
    rw [setIntegral_const, smul_eq_mul,
      (EuclideanSpace.basisFun (Fin d) ℝ).norm_eq_one, one_pow, mul_one] at hbound
    exact hbound
  have hsum :
      (∑ i : Fin d, mu * (∫ x in D, (x i - centroid D i) ^ 2)) ≤
        ∑ _i : Fin d, volume.real D :=
    Finset.sum_le_sum fun i _ => hcoord i
  have hi (i : Fin d) : Integrable (fun x : Space d => (x i - centroid D i) ^ 2)
      (volume.restrict D) := by
    have hF : ContDiff ℝ 1 (fun x : Space d => x i - centroid D i) := by fun_prop
    exact (bounded_contDiff_hasH1Gradient hD hbD hF).1.integrable_sq
  have hmoment :
      (∑ i : Fin d, ∫ x in D, (x i - centroid D i) ^ 2) =
        ∫ x in D, ‖x - centroid D‖ ^ 2 := by
    rw [← integral_finsetSum Finset.univ (fun i _ => hi i)]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x => by
      change (∑ i : Fin d, (x i - centroid D i) ^ 2) = ‖x - centroid D‖ ^ 2
      rw [EuclideanSpace.real_norm_sq_eq]
      rfl
  change mu * (∫ x in D, ‖x - centroid D‖ ^ 2) ≤ (d : ℝ) * volume.real D
  rw [← hmoment, Finset.mul_sum]
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using hsum

theorem volume_inertia_bound {d : ℕ} (hd : 0 < d) {D : Set (Space d)}
    (hD : IsOpen D) (hbD : Bornology.IsBounded D) (hcD : Convex ℝ D) (hnD : D.Nonempty) :
    firstNeumannValue hd hD hbD hcD hnD * equalVolumeRadius D ^ 2 ≤ d + 2 := by
  let R := equalVolumeRadius D
  let V := volume.real D
  let mu := firstNeumannValue hd hD hbD hcD hnD
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  have hV : 0 < V :=
    ENNReal.toReal_pos (hD.measure_pos volume hnD).ne'
      (hbD.measure_lt_top (μ := volume)).ne
  have hR : 0 < R := equalVolumeRadius_pos hd hD hbD hnD
  have hmu : 0 ≤ mu := by
    unfold mu firstNeumannValue
    exact Variational.formValue_nonneg _ _
      (WeightedSobolev.scalarMap_norm_le_one (BoundedWeight.one (volume.restrict D))) 1
  have hRay : mu * (∫ x in D, ‖x - centroid D‖ ^ 2) ≤ (d : ℝ) * V := by
    exact firstNeumann_mul_inertia_le hd hD hbD hcD hnD
  have hI := inertia_ge_centered_ball hD hbD (centroid D) hR
    (equalVolumeRadius_volume hd hD hbD hnD (centroid D))
  rw [centered_ball_inertia hd (centroid D) hR] at hI
  have hpow : Polar.unitBallVolume d * R ^ (d + 2) = V * R ^ 2 := by
    rw [pow_add, equalVolumeRadius_pow hd hD hbD hnD]
    unfold V R
    field_simp [(Polar.unitBallVolume_pos d).ne']
  have hI' : ((d : ℝ) / (d + 2)) * V * R ^ 2 ≤
      ∫ x in D, ‖x - centroid D‖ ^ 2 := by
    calc
      _ = ((d : ℝ) / (d + 2)) * (V * R ^ 2) := by ring
      _ = ((d : ℝ) / (d + 2)) *
          (Polar.unitBallVolume d * R ^ (d + 2)) := by rw [hpow]
      _ = ((d : ℝ) / (d + 2)) * Polar.unitBallVolume d * R ^ (d + 2) := by ring
      _ ≤ _ := hI
  have hcombined : mu * (((d : ℝ) / (d + 2)) * V * R ^ 2) ≤ (d : ℝ) * V :=
    (mul_le_mul_of_nonneg_left hI' hmu).trans hRay
  have hcoef : 0 < ((d : ℝ) / (d + 2)) * V := by positivity
  have hrearranged :
      (((d : ℝ) / (d + 2)) * V) * (mu * R ^ 2) ≤
        (((d : ℝ) / (d + 2)) * V) * ((d : ℝ) + 2) := by
    calc
      _ = mu * (((d : ℝ) / (d + 2)) * V * R ^ 2) := by ring
      _ ≤ (d : ℝ) * V := hcombined
      _ = (((d : ℝ) / (d + 2)) * V) * ((d : ℝ) + 2) := by
        field_simp
        <;> ring
  exact le_of_mul_le_mul_left hrearranged hcoef

end HotSpots.VolumeInertia
