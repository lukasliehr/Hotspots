import HotSpots.Core.Potential.CoreStatisticsBounds
import HotSpots.Core.Potential.ExcessSmoothPieces

/-! Every line has only finitely many nonconstant crossings of the coordinate break hyperplanes. -/

noncomputable section
set_option autoImplicit false
open Set
open scoped ContDiff BigOperators

namespace HotSpots.CoreStatistics

variable {n : ℕ}

def line (y v : Space n) (t : ℝ) : Space n := y + t • v

@[simp] theorem line_apply (y v : Space n) (t : ℝ) (i : Fin n) :
    line y v t i = y i + t * v i := rfl

theorem line_contDiff (y v : Space n) : ContDiff ℝ ∞ (line y v) := by
  unfold line
  fun_prop

theorem line_hasDerivAt (y v : Space n) (t : ℝ) : HasDerivAt (line y v) v t := by
  unfold line
  simpa using ((hasDerivAt_id t).smul_const v).const_add y

def badTimes (y v : Space n) : Finset ℝ := by
  classical
  exact Finset.univ.biUnion fun i : Fin n => if v i = 0 then ∅ else {(-1 - y i) / v i, (1 - y i) / v i}

theorem regular_coordinate {y v : Space n} {t : ℝ} (ht : t ∉ badTimes y v)
    (i : Fin n) (hv : v i ≠ 0) : line y v t i ≠ -1 ∧ line y v t i ≠ 1 := by
  classical
  have hi : t ∉ ({(-1 - y i) / v i, (1 - y i) / v i} : Finset ℝ) := by
    intro h
    apply ht
    apply Finset.mem_biUnion.mpr
    exact ⟨i, Finset.mem_univ i, by simpa only [hv, ↓reduceIte] using h⟩
  constructor
  · intro h
    change y i + t * v i = -1 at h
    have he : t = (-1 - y i) / v i := (eq_div_iff hv).mpr (by linarith)
    apply hi
    simp [he]
  · intro h
    change y i + t * v i = 1 at h
    have he : t = (1 - y i) / v i := (eq_div_iff hv).mpr (by linarith)
    apply hi
    simp [he]

theorem excess_average_line_contDiffAt {y v : Space n} {t : ℝ} (ht : t ∉ badTimes y v) :
    ContDiffAt ℝ ∞ (fun s => Empirical.average Clipping.excess (line y v s)) t := by
  have hi (i : Fin n) : ContDiffAt ℝ ∞ (fun s => Clipping.excess (line y v s i)) t := by
    by_cases hv : v i = 0
    · have he : (fun s => Clipping.excess (line y v s i)) = fun _ : ℝ => Clipping.excess (y i) := by
        funext s
        simp only [line_apply, hv, mul_zero, add_zero]
      rw [he]
      exact contDiffAt_const
    · have hx := regular_coordinate ht i hv
      exact (Clipping.excess_contDiffAt hx.1 hx.2).comp t
        (((Empirical.coordinate i).contDiff.comp (line_contDiff y v)).contDiffAt)
  unfold Empirical.average
  fun_prop

theorem line_contDiffAt {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) {y v : Space n} {t : ℝ}
    (ht : t ∉ badTimes y v) : ContDiffAt ℝ ∞ (fun s => statistics ψ (line y v s)) t := by
  have hi (i : Fin 3) : ContDiffAt ℝ ∞ (fun s => component ψ i (line y v s)) t := by
    fin_cases i
    · exact ((Empirical.average_contDiff (show ContDiff ℝ ∞ (fun r : ℝ => r ^ 2) by fun_prop)).comp
        (line_contDiff y v)).contDiffAt
    · exact ((Empirical.average_contDiff hψ).comp (line_contDiff y v)).contDiffAt
    · exact excess_average_line_contDiffAt ht
  unfold statistics
  exact PiLp.contDiff_toLp.contDiffAt.comp t (contDiffAt_pi.mpr hi)

theorem constant_break_excess {y v : Space n} (i : Fin n) (hv : v i = 0)
    (hy : y i = -1 ∨ y i = 1) :
    (fun t : ℝ => Clipping.excess (line y v t i)) = (fun _ : ℝ => 0) := by
  funext t
  rw [line_apply, hv, mul_zero, add_zero]
  apply Clipping.excess_middle
  rcases hy with hy | hy <;> simp [hy]

theorem constant_break_derivatives {y v : Space n} (i : Fin n) (hv : v i = 0)
    (hy : y i = -1 ∨ y i = 1) (t : ℝ) :
    deriv (fun s => Clipping.excess (line y v s i)) t = 0 ∧
    deriv (deriv (fun s => Clipping.excess (line y v s i))) t = 0 := by
  rw [constant_break_excess i hv hy]
  simp

end HotSpots.CoreStatistics
