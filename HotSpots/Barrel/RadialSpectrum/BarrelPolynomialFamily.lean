import HotSpots.Barrel.RadialSpectrum.BarrelPolynomialRayleigh
import HotSpots.Barrel.RadialSpectrum.BarrelSpectrum

/-! Every premise of the conditional radial spectral family is supplied by
the polynomial construction once its three quantitative tail bounds hold. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal

namespace HotSpots.Barrel.PolynomialBase
open WeightedSobolev

variable {k : ℕ} {D : Set (Space k)} (B : PolynomialBase D) {T : ℝ} (hT : 0 < T)

def slope (p : ℕ) : ℝ≥0 := ⟨Real.sqrt (2 * T / p), Real.sqrt_nonneg _⟩ * B.L

theorem slope_tendsto : Tendsto (fun p => (B.slope (T := T) p : ℝ)) atTop (𝓝 0) := by
  have h := ((Real.continuous_sqrt.tendsto 0).comp
    (tendsto_const_div_atTop_nhds_zero_nat (2 * T))).mul_const (B.L : ℝ)
  change Tendsto (fun p : ℕ => Real.sqrt (2 * T / p) * (B.L : ℝ)) atTop (𝓝 0)
  simpa only [Function.comp_def, Real.sqrt_zero, zero_mul] using h

variable (p : ℕ → ℕ) (hp : ∀ j, 0 < p j) (hMp : ∀ j, 2 * B.M < (p j : ℝ))
  (ht : Tendsto p atTop atTop)

def radialFamily (hδ : ∀ j, B.densityError (p j) ≤ 1 / 2)
    (ha : ∀ j, (B.slope (T := T) (p j) : ℝ) < 1)
    (hgap : ∀ j, B.barrelValue hT (p j) (hp j) (hMp j) < angularThreshold T (p j)) :
    RadialSpectralFamily B.weight B.domain.2.1 T where
  p := p
  p_pos := hp
  p_tendsto := ht
  W j := B.barrelDensity hT (p j) (hp j) (hMp j)
  R j := radius (p j) T B.potential
  continuous j := radius_continuousOn _ _ B.continuous
  positive j x hx := B.radius_positive hT _ (hp j) (hMp j) x (subset_closure hx)
  probability j := B.barrel_probability hT _ (hp j) (hMp j)
  a j := B.slope (T := T) (p j)
  a_tendsto := B.slope_tendsto.comp ht
  a_small := ha
  lipschitz j := radius_lipschitzOn B.lipschitz (hp j) hT.le
  C j := ⟨Real.sqrt (2 * T * p j), Real.sqrt_nonneg _⟩
  bound j x hx := radius_le_scale _ _ (B.bounds x (subset_closure hx)).1
  scale j := (Real.sq_sqrt (by positivity)).le
  rmin j := Real.sqrt (2 * T * p j) / 2
  rmin_pos j := div_pos (Real.sqrt_pos.mpr (by have h := hp j; positivity)) (by norm_num)
  lower j := B.radius_lower hT _ (hp j) (hMp j)
  bounded := B.domain.2.2.1
  nonempty := B.domain.1
  smoothDensity j := B.barrel_smooth hT _ (hp j) (hMp j)
  density j := B.relative (p j) (hp j) (hMp j)
  measurable j := B.relative_measurable _ _ _
  density_measure j := (B.barrel_profile hT _ (hp j) (hMp j)).trans (B.relative_measure _ _ _).symm
  delta j := B.densityError (p j)
  delta_tendsto := B.densityError_tendsto.comp ht
  density_close j := ⟨B.densityError_nonneg _, hδ j, B.relative_close _ _ _⟩
  value j := B.barrelValue hT (p j) (hp j) (hMp j)
  value_ne_zero j := (B.barrelValue_pos hT _ (hp j) (hMp j)).ne'
  unit_exists j := B.barrel_unit_exists hT _ (hp j) (hMp j)
  gap j := by
    change B.barrelValue hT (p j) (hp j) (hMp j) <
      ((p j : ℝ) - 1) / Real.sqrt (2 * T * p j) ^ 2
    rw [angularThreshold_sqrt hT (hp j)]
    exact hgap j

include ht in
theorem spectral_tail (hsep : 2 * T * B.value < 1) :
    ∀ᶠ j in atTop, B.densityError (p j) ≤ 1 / 2 ∧
      (B.slope (T := T) (p j) : ℝ) < 1 ∧
      B.barrelValue hT (p j) (hp j) (hMp j) < angularThreshold T (p j) := by
  have hd := (B.densityError_tendsto.comp ht).eventually
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  have ha := ((B.slope_tendsto (T := T)).comp ht).eventually
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1))
  have hvalue : B.value < 1 / (2 * T) := (lt_div_iff₀ (by positivity)).mpr (by nlinarith)
  let ε := (1 / (2 * T) - B.value) / 2
  have hε : 0 < ε := half_pos (sub_pos.mpr hvalue)
  have hu := B.barrel_value_upper p hp hMp ht hT ε hε
  have hg := ((angularThreshold_tendsto hT).comp ht).eventually
    (eventually_gt_nhds (show B.value + ε < 1 / (2 * T) by dsimp only [ε]; linarith))
  filter_upwards [hd, ha, hu, hg] with j hjδ hja hjv hjg
  exact ⟨hjδ.le, hja, hjv.trans hjg⟩

end HotSpots.Barrel.PolynomialBase
