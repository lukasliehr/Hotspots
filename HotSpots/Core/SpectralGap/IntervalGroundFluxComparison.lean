import HotSpots.Core.Interval.IntervalPerturbedGround
import HotSpots.Core.SpectralGap.CylinderAxialTest

/-! The actual interval ground profile and its flux against every larger axial drift. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ContDiff

namespace HotSpots.CoreMixed

def profile {A : ℝ} (hA : 0 < A) (ε : ℝ) : ℝ → ℝ := (IntervalPerturbation.ground hA 2 ε).value

def slope {A : ℝ} (hA : 0 < A) (ε : ℝ) : ℝ → ℝ := derivWithin (profile hA ε) (Icc 0 A)

def baseline {A : ℝ} (hA : 0 < A) (ε : ℝ) : ℝ := IntervalPerturbation.mixedValue hA 2 ε 0

theorem profile_smooth {A : ℝ} (hA : 0 < A) (ε : ℝ) : ContDiffOn ℝ 2 (profile hA ε) (Icc 0 A) :=
  (IntervalPerturbation.ground hA 2 ε).smooth

theorem slope_smooth {A : ℝ} (hA : 0 < A) (ε : ℝ) : ContDiffOn ℝ 1 (slope hA ε) (Icc 0 A) :=
  (profile_smooth hA ε).derivWithin (uniqueDiffOn_Icc hA) (by norm_num)

theorem profile_derivative {A : ℝ} (hA : 0 < A) (ε : ℝ) {x : ℝ} (hx : x ∈ Ioo 0 A) :
    HasDerivAt (profile hA ε) (slope hA ε x) x :=
  (((profile_smooth hA ε).differentiableOn (by norm_num)) x (Ioo_subset_Icc_self hx)).hasDerivWithinAt.hasDerivAt
    (Icc_mem_nhds hx.1 hx.2)

theorem profile_zero {A : ℝ} (hA : 0 < A) (ε : ℝ) : profile hA ε 0 = 0 :=
  (IntervalPerturbation.ground hA 2 ε).left_zero

theorem slope_right {A : ℝ} (hA : 0 < A) (ε : ℝ) : slope hA ε A = 0 :=
  (IntervalPerturbation.ground hA 2 ε).right_neumann

theorem profile_positive {A : ℝ} (hA : 0 < A) (ε : ℝ) {x : ℝ} (hx : x ∈ Ioc 0 A) :
    0 < profile hA ε x := (IntervalPerturbation.ground hA 2 ε).positive x hx

theorem slope_positive {A : ℝ} (hA : 0 < A) (ε : ℝ) {x : ℝ} (hx : x ∈ Ico 0 A) :
    0 < slope hA ε x := (IntervalPerturbation.ground hA 2 ε).derivative_positive x hx

def flux {A : ℝ} (hA : 0 < A) (ε a : ℝ) (x : ℝ) : ℝ :=
  IntervalPerturbation.density a ε x * slope hA ε x

theorem density_ratio (a ε x : ℝ) : IntervalPerturbation.density a ε x =
    IntervalPerturbation.density 2 ε x * Real.exp (-(a - 2) * x) := by
  unfold IntervalPerturbation.density
  rw [← Real.exp_add]
  congr 1
  ring

theorem flux_smooth {A : ℝ} (hA : 0 < A) (ε a : ℝ) : ContDiffOn ℝ 1 (flux hA ε a) (Icc 0 A) :=
  ((IntervalPerturbation.density_smooth a ε).of_le (by simp)).contDiffOn.mul (slope_smooth hA ε)

theorem flux_right {A : ℝ} (hA : 0 < A) (ε a : ℝ) : flux hA ε a A = 0 := by
  rw [flux, slope_right, mul_zero]

theorem flux_derivative {A : ℝ} (hA : 0 < A) (ε a : ℝ) {x : ℝ} (hx : x ∈ Ioo 0 A) :
    HasDerivAt (flux hA ε a)
      (-(baseline hA ε * profile hA ε x + (a - 2) * slope hA ε x) *
        IntervalPerturbation.density a ε x) x := by
  have hbase := ((IntervalPerturbation.ground hA 2 ε).equation x (Ioo_subset_Icc_self hx)).hasDerivAt
    (Icc_mem_nhds hx.1 hx.2)
  have hexp : HasDerivAt (fun t : ℝ => Real.exp (-(a - 2) * t))
      (Real.exp (-(a - 2) * x) * (-(a - 2))) x := by
    convert ((hasDerivAt_id x).const_mul (-(a - 2))).exp using 1 <;> first | rfl | (dsimp; ring)
  have he : flux hA ε a = fun t =>
      (IntervalPerturbation.density 2 ε t * slope hA ε t) * Real.exp (-(a - 2) * t) := by
    funext t
    rw [flux, density_ratio]
    ring
  rw [he, density_ratio]
  convert hbase.fun_mul hexp using 1 <;> first | rfl | (dsimp [baseline, slope, profile]; ring)

end HotSpots.CoreMixed
