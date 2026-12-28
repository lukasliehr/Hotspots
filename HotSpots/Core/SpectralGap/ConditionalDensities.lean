import HotSpots.Core.SpectralGap.ConditionalKernel
import HotSpots.Sobolev.Cylinder.CylinderGeometry

/-! The actual joint exponential density and its transverse marginal,
with explicit bounds on a bounded cylinder. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.ConditionalKernel

open IntervalPerturbation

def gaussianFactor {n : ℕ} (y : Space n) : ℝ := Real.exp (-‖y‖ ^ 2)

def jointDensity {n : ℕ} (ε : ℝ) (a : Space n → ℝ) (z : Space (n + 1)) : ℝ :=
  gaussianFactor (Cylinder.coordinate n z).2 * density (a (Cylinder.coordinate n z).2) ε (Cylinder.coordinate n z).1

def marginalDensity {n : ℕ} (A ε : ℝ) (a : Space n → ℝ) (y : Space n) : ℝ :=
  gaussianFactor y * partition A ε (a y)

theorem gaussianFactor_pos {n : ℕ} (y : Space n) : 0 < gaussianFactor y := Real.exp_pos _

theorem gaussianFactor_le_one {n : ℕ} (y : Space n) : gaussianFactor y ≤ 1 :=
  Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))

theorem gaussianFactor_lower {n : ℕ} {R : ℝ} {y : Space n} (hy : ‖y‖ ≤ R) :
    Real.exp (-R ^ 2) ≤ gaussianFactor y := by
  apply Real.exp_le_exp.mpr
  have hsq := pow_le_pow_left₀ (norm_nonneg y) hy 2
  linarith

theorem gaussianFactor_continuous (n : ℕ) : Continuous (gaussianFactor (n := n)) := by
  unfold gaussianFactor
  fun_prop

theorem jointDensity_pos {n : ℕ} (ε : ℝ) (a : Space n → ℝ) (z : Space (n + 1)) :
    0 < jointDensity ε a z := mul_pos (gaussianFactor_pos _) (density_pos _ _ _)

theorem marginalDensity_pos {n : ℕ} {A : ℝ} (hA : 0 < A) (ε : ℝ) (a : Space n → ℝ) (y : Space n) :
    0 < marginalDensity A ε a y := mul_pos (gaussianFactor_pos _) (partition_pos hA ε (a y))

theorem jointDensity_point {n : ℕ} (ε : ℝ) (a : Space n → ℝ) (x : ℝ) (y : Space n) :
    jointDensity ε a (Cylinder.point n (x, y)) = gaussianFactor y * density (a y) ε x := by
  simp only [jointDensity, Cylinder.coordinate_point]

theorem jointDensity_continuousOn {n : ℕ} {A : ℝ} (ε : ℝ) {B : Set (Space n)}
    {a : Space n → ℝ} (ha : ContinuousOn a B) : ContinuousOn (jointDensity ε a) (Cylinder.domain A B) := by
  have hac : ContinuousOn (fun z : Space (n + 1) => a (Cylinder.coordinate n z).2) (Cylinder.domain A B) :=
    ha.comp (Cylinder.coordinate n).continuous.snd.continuousOn (fun z hz => hz.2)
  unfold jointDensity gaussianFactor density
  fun_prop

theorem marginalDensity_continuousOn {n : ℕ} (A ε : ℝ) {B : Set (Space n)}
    {a : Space n → ℝ} (ha : ContinuousOn a B) : ContinuousOn (marginalDensity A ε a) B :=
  (gaussianFactor_continuous n).continuousOn.mul ((partition_continuous A ε).comp_continuousOn ha)

def densityLower (A ε b R : ℝ) : ℝ := Real.exp (-R ^ 2) * Real.exp (-b * A - ε * A ^ 2)

theorem densityLower_pos (A ε b R : ℝ) : 0 < densityLower A ε b R := mul_pos (Real.exp_pos _) (Real.exp_pos _)

theorem axial_density_lower {A ε a b x : ℝ} (hA : 0 < A) (hε : 0 ≤ ε)
    (ha : a ∈ Icc 2 b) (hx : x ∈ Icc 0 A) : Real.exp (-b * A - ε * A ^ 2) ≤ density a ε x := by
  have ha0 : 0 ≤ a := (by norm_num : (0 : ℝ) ≤ 2).trans ha.1
  apply le_trans _ (density_lower ha0 ⟨hε, le_rfl⟩ hx)
  apply Real.exp_le_exp.mpr
  nlinarith [mul_le_mul_of_nonneg_right ha.2 hA.le]

theorem jointDensity_bounds {n : ℕ} {A ε b R : ℝ} (hA : 0 < A) (hε : 0 ≤ ε)
    {B : Set (Space n)} {a : Space n → ℝ} (ha : ∀ y ∈ B, a y ∈ Icc 2 b)
    (hR : ∀ y ∈ B, ‖y‖ ≤ R) {z : Space (n + 1)} (hz : z ∈ Cylinder.domain A B) :
    densityLower A ε b R ≤ jointDensity ε a z ∧ jointDensity ε a z ≤ 1 := by
  have hx : (Cylinder.coordinate n z).1 ∈ Icc 0 A := Ioo_subset_Icc_self hz.1
  have hy : (Cylinder.coordinate n z).2 ∈ B := hz.2
  constructor
  · exact mul_le_mul (gaussianFactor_lower (hR _ hy)) (axial_density_lower hA hε (ha _ hy) hx)
      (Real.exp_pos _).le (gaussianFactor_pos _).le
  · have ha0 : 0 ≤ a (Cylinder.coordinate n z).2 := (by norm_num : (0 : ℝ) ≤ 2).trans (ha _ hy).1
    exact (mul_le_mul (gaussianFactor_le_one _) (density_le_one ha0 hε hx.1)
      (density_pos _ _ _).le (by norm_num : (0 : ℝ) ≤ 1)).trans_eq (one_mul 1)

theorem marginalDensity_bounds {n : ℕ} {A ε b R : ℝ} (hA : 0 < A) (hε : 0 ≤ ε)
    {B : Set (Space n)} {a : Space n → ℝ} (ha : ∀ y ∈ B, a y ∈ Icc 2 b)
    (hR : ∀ y ∈ B, ‖y‖ ≤ R) {y : Space n} (hy : y ∈ B) :
    A * densityLower A ε b R ≤ marginalDensity A ε a y ∧ marginalDensity A ε a y ≤ A := by
  obtain ⟨hp, hlo, hhi⟩ := partition_bounds_on hA hε ha y hy
  constructor
  · have h := mul_le_mul (gaussianFactor_lower (hR y hy)) hlo
      (mul_pos hA (Real.exp_pos _)).le (gaussianFactor_pos y).le
    unfold densityLower marginalDensity
    nlinarith
  · exact (mul_le_mul (gaussianFactor_le_one y) hhi hp.le (by norm_num : (0 : ℝ) ≤ 1)).trans_eq (one_mul A)

theorem marginal_times_rho {n : ℕ} {A : ℝ} (hA : 0 < A) (ε : ℝ) (a : Space n → ℝ)
    (y : Space n) (x : ℝ) :
    marginalDensity A ε a y * rho A ε (a y) x = jointDensity ε a (Cylinder.point n (x, y)) := by
  rw [jointDensity_point]
  unfold marginalDensity rho
  field_simp [(partition_pos hA ε (a y)).ne']

end HotSpots.ConditionalKernel
