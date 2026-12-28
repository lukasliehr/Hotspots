import HotSpots.Core.SpectralGap.GaussianBallIntegration
import HotSpots.Heat.Gradient.QuadraticParabolicBarrier

/-! Smooth sublevel and normalized quadratic-potential facts for the
Gaussian ball used by the transverse Ornstein--Uhlenbeck heat. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Metric
open scoped ContDiff NNReal

namespace HotSpots.GaussianBall

def radius (n : ℕ) : ℝ := 2 * Real.sqrt (n : ℝ)

theorem radius_pos {n : ℕ} (hn : 0 < n) : 0 < radius n := by
  unfold radius
  positivity

def ouDomain (n : ℕ) : Set (Space n) := ball 0 (radius n)

def ouWeight {n : ℕ} (hn : 0 < n) : WeightedSobolev.Weight (ouDomain n) :=
  weight n hn (radius_pos hn)

theorem ouDomain_open (n : ℕ) : IsOpen (ouDomain n) := isOpen_ball

theorem ouDomain_bounded (n : ℕ) : Bornology.IsBounded (ouDomain n) := Metric.isBounded_ball

theorem ouDomain_convex (n : ℕ) : Convex ℝ (ouDomain n) := convex_ball 0 (radius n)

theorem ouDomain_nonempty {n : ℕ} (hn : 0 < n) : (ouDomain n).Nonempty :=
  ⟨0, by simpa [ouDomain] using radius_pos hn⟩

def potential (n : ℕ) (R : ℝ) (x : Space n) : ℝ :=
  ‖x‖ ^ 2 + Real.log (normalization n R)

theorem potential_smooth (n : ℕ) (R : ℝ) : ContDiff ℝ ∞ (potential n R) := by
  exact (contDiff_norm_sq ℝ).add contDiff_const

theorem potential_convex (n : ℕ) (R : ℝ) (S : Set (Space n)) (hS : Convex ℝ S) :
    ConvexOn ℝ S (potential n R) := by
  exact ((convexOn_norm hS).pow (fun {_} _ => norm_nonneg _) 2).add_const _

theorem potential_gradient (n : ℕ) (R : ℝ) (x : Space n) :
    gradient (potential n R) x = (2 : ℝ) • x := by
  have he : potential n R = fun y => ClassicalPDE.radiusSquare 0 y + Real.log (normalization n R) := by
    funext y
    simp [potential, ClassicalPDE.radiusSquare]
  rw [he]
  change gradient (fun y => ClassicalPDE.radiusSquare 0 y + Real.log (normalization n R)) x = _
  rw [show gradient (fun y => ClassicalPDE.radiusSquare 0 y + Real.log (normalization n R)) x =
      gradient (ClassicalPDE.radiusSquare 0) x by simp only [gradient, fderiv_add_const]]
  simpa using ClassicalPDE.radiusSquare_gradient (0 : Space n) x

theorem potential_density (n : ℕ) (hn : 0 < n) {R : ℝ} (hR : 0 < R) (x : Space n) :
    ((weight n hn hR).density x : ℝ) = Real.exp (-(potential n R x)) := by
  rw [weight_real_density]
  unfold normalizedDensity density potential
  rw [neg_add, Real.exp_add]
  simp only [Real.exp_neg, Real.exp_log (normalization_pos hn hR)]
  ring

theorem potential_monotone (n : ℕ) (R : ℝ) (x y : Space n) :
    2 * ‖x - y‖ ^ 2 =
      inner ℝ (gradient (potential n R) x - gradient (potential n R) y) (x - y) := by
  rw [potential_gradient, potential_gradient]
  have he : (2 : ℝ) • x - (2 : ℝ) • y = (2 : ℝ) • (x - y) := by module
  rw [he, real_inner_smul_left, real_inner_self_eq_norm_sq]

theorem quadratic_sublevel_eq_ball {n : ℕ} {R : ℝ} (hR : 0 < R) :
    {x : Space n | ClassicalPDE.radiusSquare 0 x < R ^ 2} = ball 0 R := by
  ext x
  simp only [mem_setOf_eq, mem_ball, dist_zero_right, ClassicalPDE.radiusSquare, sub_zero]
  exact sq_lt_sq₀ (norm_nonneg x) hR.le

theorem quadratic_convex (n : ℕ) :
    ConvexOn ℝ (univ : Set (Space n)) (ClassicalPDE.radiusSquare 0) := by
  apply ((convexOn_norm (convex_univ : Convex ℝ (univ : Set (Space n)))).pow
    (fun {_} _ => norm_nonneg _) 2).congr
  intro x _
  simp [ClassicalPDE.radiusSquare]

theorem quadratic_boundary_gradient_ne_zero {n : ℕ} {R : ℝ} (hR : 0 < R)
    {x : Space n} (hx : ClassicalPDE.radiusSquare 0 x = R ^ 2) :
    gradient (ClassicalPDE.radiusSquare 0) x ≠ 0 := by
  rw [ClassicalPDE.radiusSquare_gradient, sub_zero]
  intro hzero
  have hxzero : x = 0 := by
    calc
      x = (2 : ℝ)⁻¹ • ((2 : ℝ) • x) :=
        (inv_smul_smul₀ (by norm_num : (2 : ℝ) ≠ 0) x).symm
      _ = 0 := by rw [hzero]; simp
  subst x
  simp only [ClassicalPDE.radiusSquare, sub_zero, norm_zero,
    zero_pow (by decide : (2 : ℕ) ≠ 0)] at hx
  nlinarith

end HotSpots.GaussianBall
