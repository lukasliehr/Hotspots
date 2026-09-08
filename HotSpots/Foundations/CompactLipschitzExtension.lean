import HotSpots.Foundations.CorePotentialRegularity

/-! The attained infimum extension from a nonempty compact set. -/

noncomputable section
set_option autoImplicit false
open Set Metric
open scoped NNReal

namespace HotSpots.CompactExtension

variable {E : Type*} [NormedAddCommGroup E]
  {K : Set E} (hc : IsCompact K) (hn : K.Nonempty) {v : E → ℝ} {L : ℝ≥0}
  (hv : LipschitzOnWith L v K)

include hc hn hv in
theorem minimum_exists (z : E) :
    ∃ a ∈ K, ∀ b ∈ K, v a + L * ‖z - a‖ ≤ v b + L * ‖z - b‖ := by
  exact hc.exists_isMinOn hn (hv.continuousOn.add
    (continuous_const.mul (continuous_const.sub continuous_id).norm).continuousOn)

def minimizer (z : E) : E := (minimum_exists hc hn hv z).choose

theorem minimizer_mem (z : E) : minimizer hc hn hv z ∈ K :=
  (minimum_exists hc hn hv z).choose_spec.1

def extension (z : E) : ℝ := v (minimizer hc hn hv z) + L * ‖z - minimizer hc hn hv z‖

theorem extension_le (z : E) {a : E} (ha : a ∈ K) :
    extension hc hn hv z ≤ v a + L * ‖z - a‖ :=
  (minimum_exists hc hn hv z).choose_spec.2 a ha

theorem extension_eq {z : E} (hz : z ∈ K) : extension hc hn hv z = v z := by
  apply le_antisymm
  · simpa only [sub_self, norm_zero, mul_zero, add_zero] using extension_le hc hn hv z hz
  · have h := hv.dist_le_mul z hz (minimizer hc hn hv z) (minimizer_mem hc hn hv z)
    rw [Real.dist_eq, dist_eq_norm] at h
    have hh := (abs_le.mp h).2
    unfold extension
    linarith

theorem extension_le_add (z w : E) :
    extension hc hn hv z ≤ extension hc hn hv w + L * ‖z - w‖ := by
  have hnrm : ‖z - minimizer hc hn hv w‖ ≤ ‖z - w‖ + ‖w - minimizer hc hn hv w‖ :=
    by simpa only [dist_eq_norm] using dist_triangle z w (minimizer hc hn hv w)
  calc
    _ ≤ v (minimizer hc hn hv w) + L * ‖z - minimizer hc hn hv w‖ :=
      extension_le hc hn hv z (minimizer_mem hc hn hv w)
    _ ≤ v (minimizer hc hn hv w) + L * (‖z - w‖ + ‖w - minimizer hc hn hv w‖) :=
      add_le_add_right (mul_le_mul_of_nonneg_left hnrm L.coe_nonneg) _
    _ = _ := by unfold extension; ring

theorem extension_lipschitz : LipschitzWith L (extension hc hn hv) := by
  apply LipschitzWith.of_dist_le_mul
  intro z w
  rw [Real.dist_eq, dist_eq_norm, abs_le]
  have hzw := extension_le_add hc hn hv z w
  have hwz := extension_le_add hc hn hv w z
  rw [norm_sub_rev w z] at hwz
  constructor <;> linarith

theorem extension_shift_bound {S : Set E} (hS : Bornology.IsBounded S) :
    ∃ c : ℝ, ∀ z ∈ S, 1 ≤ extension hc hn hv z + c := by
  obtain ⟨R, _, hR⟩ := hS.exists_pos_norm_le
  refine ⟨1 - extension hc hn hv 0 + L * R, ?_⟩
  intro z hz
  have h := extension_le_add hc hn hv 0 z
  simp only [zero_sub, norm_neg] at h
  have hmul := mul_le_mul_of_nonneg_left (hR z hz) L.coe_nonneg
  linarith

end HotSpots.CompactExtension
