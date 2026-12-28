import HotSpots.Sobolev.Cylinder.CylinderAxialDerivative
import HotSpots.Sobolev.Cylinder.CylinderSlab

/-! Smooth cutoffs away from the two axial endpoints. Their derivatives
vanish in every transverse direction, and they become one in the interior. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ContDiff Topology

namespace HotSpots.Cylinder

def cutoffProfile (a b r s : ℝ) : ℝ :=
  Real.smoothTransition (r * (s - a) - 1) * Real.smoothTransition (r * (b - s) - 1)

theorem cutoffProfile_contDiff (a b r : ℝ) : ContDiff ℝ ∞ (cutoffProfile a b r) := by
  unfold cutoffProfile
  fun_prop

theorem cutoffProfile_nonneg (a b r s : ℝ) : 0 ≤ cutoffProfile a b r s :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

theorem cutoffProfile_le_one (a b r s : ℝ) : cutoffProfile a b r s ≤ 1 := by
  calc
    _ ≤ 1 * Real.smoothTransition (r * (b - s) - 1) :=
      mul_le_mul_of_nonneg_right (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
    _ ≤ _ := by simpa only [one_mul] using Real.smoothTransition.le_one (r * (b - s) - 1)

theorem cutoffProfile_one {a b r s : ℝ} (hl : 2 ≤ r * (s - a)) (hr : 2 ≤ r * (b - s)) :
    cutoffProfile a b r s = 1 := by
  rw [cutoffProfile, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ r * (s - a) - 1),
    Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ r * (b - s) - 1), one_mul]

theorem cutoffProfile_support {a b r s : ℝ} (hr : 0 < r) (hs : cutoffProfile a b r s ≠ 0) :
    a + 1 / r ≤ s ∧ s ≤ b - 1 / r := by
  have hleft : 0 < r * (s - a) - 1 := by
    by_contra h
    exact (mul_ne_zero_iff.mp hs).1 (Real.smoothTransition.zero_of_nonpos (not_lt.mp h))
  have hright : 0 < r * (b - s) - 1 := by
    by_contra h
    exact (mul_ne_zero_iff.mp hs).2 (Real.smoothTransition.zero_of_nonpos (not_lt.mp h))
  have hl : 1 / r < s - a := (div_lt_iff₀ hr).mpr (by nlinarith)
  have hh : 1 / r < b - s := (div_lt_iff₀ hr).mpr (by nlinarith)
  constructor <;> linarith

theorem cutoffProfile_eventually_one {a b s : ℝ} (hs : s ∈ Ioo a b) :
    ∀ᶠ j : ℕ in atTop, cutoffProfile a b ((j : ℝ) + 1) s = 1 := by
  obtain ⟨N, hN⟩ := exists_nat_gt (max (2 / (s - a)) (2 / (b - s)))
  refine eventually_atTop.mpr ⟨N, fun j hj => ?_⟩
  have hNj : (N : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  have hNj' : (N : ℝ) ≤ (j : ℝ) + 1 := hNj.trans (le_add_of_nonneg_right zero_le_one)
  have hleft : 2 / (s - a) ≤ (j : ℝ) + 1 := (le_max_left _ _).trans (hN.le.trans hNj')
  have hright : 2 / (b - s) ≤ (j : ℝ) + 1 := (le_max_right _ _).trans (hN.le.trans hNj')
  exact cutoffProfile_one ((div_le_iff₀ (sub_pos.mpr hs.1)).mp hleft)
    ((div_le_iff₀ (sub_pos.mpr hs.2)).mp hright)

theorem cutoffProfile_tendsto_one {a b s : ℝ} (hs : s ∈ Ioo a b) :
    Tendsto (fun j : ℕ => cutoffProfile a b ((j : ℝ) + 1) s) atTop (𝓝 1) := by
  apply tendsto_const_nhds.congr'
  exact (cutoffProfile_eventually_one hs).mono fun _ hj => hj.symm

def axialCutoff (n : ℕ) (a b r : ℝ) (z : Space (n + 1)) : ℝ := cutoffProfile a b r (axial n z)

theorem axialCutoff_contDiff (n : ℕ) (a b r : ℝ) : ContDiff ℝ ∞ (axialCutoff n a b r) :=
  (cutoffProfile_contDiff a b r).comp (axial n).contDiff

theorem axialCutoff_transverse {n : ℕ} (a b r : ℝ) (z v : Space (n + 1)) (hv : axial n v = 0) :
    fderiv ℝ (axialCutoff n a b r) z v = 0 := by
  have hq : Differentiable ℝ (cutoffProfile a b r) := (cutoffProfile_contDiff a b r).differentiable (by simp)
  change fderiv ℝ (cutoffProfile a b r ∘ axial n) z v = 0
  rw [fderiv_comp z (hq _) (axial n).differentiableAt, (axial n).fderiv]
  simp [ContinuousLinearMap.comp_apply, hv]

theorem axialCutoff_tsupport {n : ℕ} {a b r : ℝ} (hr : 0 < r) :
    tsupport (axialCutoff n a b r) ⊆ (axial n) ⁻¹' Icc (a + 1 / r) (b - 1 / r) := by
  apply closure_minimal
  · intro z hz
    exact cutoffProfile_support hr hz
  · exact isClosed_Icc.preimage (axial n).continuous

theorem axialCutoff_test_support {n : ℕ} {a b r : ℝ} {B : Set (Space n)} (hr : 0 < r)
    {φ : Space (n + 1) → ℝ} (hs : ∀ z ∈ tsupport φ, (coordinate n z).2 ∈ B) :
    tsupport (axialCutoff n a b r * φ) ⊆ slab a b B := by
  intro z hz
  have hz' := axialCutoff_tsupport hr (tsupport_mul_subset_left hz)
  have hpos : 0 < 1 / r := one_div_pos.mpr hr
  refine ⟨⟨?_, ?_⟩, hs z (tsupport_mul_subset_right hz)⟩
  · change a < axial n z
    linarith [hz'.1]
  · change axial n z < b
    linarith [hz'.2]

end HotSpots.Cylinder
