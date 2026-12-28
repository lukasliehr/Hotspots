import HotSpots.Barrel.RadialSpectrum.BarrelRadialMoments

/-! Exact restrictions of the actual radial probability away from its null endpoint. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal NNReal

namespace HotSpots.Barrel

theorem beta_ae_mem {p : ℕ} (hp : 0 < p) : ∀ᵐ s ∂beta p, s ∈ Ioo (0 : ℝ) 1 := by
  rw [beta_density hp]
  exact (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioo)

theorem beta_restrict_density {p : ℕ} (hp : 0 < p) {a : ℝ} (ha : 0 ≤ a) :
    (beta p).restrict (Ioo a 1) = (volume.restrict (Ioo a 1)).withDensity
      (fun s => ENNReal.ofReal ((p : ℝ) * s ^ (p - 1))) := by
  rw [beta_density hp, restrict_withDensity measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo]
  rw [inter_eq_left.mpr (Ioo_subset_Ioo ha le_rfl)]

theorem beta_setIntegral {p : ℕ} (hp : 0 < p) {a : ℝ} (ha : 0 ≤ a) (f : ℝ → ℝ) :
    (∫ s in Ioo a 1, f s ∂beta p) = ∫ s in Ioo a 1, (p : ℝ) * s ^ (p - 1) * f s := by
  rw [beta_restrict_density hp ha, integral_withDensity_eq_integral_toReal_smul
    (by fun_prop : Measurable (fun s : ℝ => ENNReal.ofReal ((p : ℝ) * s ^ (p - 1))))
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  change (ENNReal.ofReal ((p : ℝ) * s ^ (p - 1))).toReal • f s = (p : ℝ) * s ^ (p - 1) * f s
  rw [ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (ha.trans hs.1.le) _)), smul_eq_mul]

theorem beta_restrict_self {p : ℕ} (hp : 0 < p) : (beta p).restrict (Ioo (0 : ℝ) 1) = beta p :=
  Measure.restrict_eq_self_of_ae_mem (beta_ae_mem hp)

end HotSpots.Barrel
