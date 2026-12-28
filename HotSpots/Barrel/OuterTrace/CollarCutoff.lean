import HotSpots.Sobolev.Approximation.LipschitzWeakGradient
import HotSpots.Sobolev.Calculus.WeakGradientLevelSet

/-! A scalar cutoff with an explicit collar and Lipschitz constant.
All weak-gradient claims are constructed from the actual Lipschitz function. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal

namespace HotSpots.CollarCutoff

def value (delta : ℝ≥0) (s : ℝ) : ℝ :=
  min 1 (max ((1 - (delta : ℝ) - s) / delta) 0)

theorem bounds (delta : ℝ≥0) (s : ℝ) :
    0 ≤ value delta s ∧ value delta s ≤ 1 :=
  ⟨le_min zero_le_one (le_max_right _ _), min_le_left _ _⟩

theorem eq_one {delta : ℝ≥0} (hd : 0 < delta) {s : ℝ}
    (hs : s ≤ 1 - 2 * (delta : ℝ)) : value delta s = 1 := by
  have hdr : 0 < (delta : ℝ) := by exact_mod_cast hd
  apply min_eq_left
  apply le_trans _ (le_max_left _ _)
  apply (le_div_iff₀ hdr).mpr
  linarith

theorem eq_zero {delta : ℝ≥0} (hd : 0 < delta) {s : ℝ}
    (hs : 1 - (delta : ℝ) ≤ s) : value delta s = 0 := by
  have hdr : 0 < (delta : ℝ) := by exact_mod_cast hd
  have hq : (1 - (delta : ℝ) - s) / delta ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) hdr.le
  simp only [value, max_eq_right hq, min_eq_right zero_le_one]

theorem lipschitz {delta : ℝ≥0} (hd : 0 < delta) :
    LipschitzWith delta⁻¹ (value delta) := by
  have hdr : 0 < (delta : ℝ) := by exact_mod_cast hd
  have h : LipschitzWith delta⁻¹
      (fun s : ℝ => (1 - (delta : ℝ) - s) / delta) := by
    apply LipschitzWith.of_dist_le_mul
    intro s t
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_inv]
    have he : (1 - (delta : ℝ) - s) / delta -
        (1 - (delta : ℝ) - t) / delta = -(s - t) / delta := by ring
    rw [he, abs_div, abs_neg, abs_of_pos hdr]
    exact le_of_eq (by ring)
  exact (h.max_const 0).const_min 1

variable {d : ℕ} {D : Set (Space d)} {rho : Space d → ℝ} {K delta : ℝ≥0}

theorem comp_lipschitz (hd : 0 < delta) (hrho : LipschitzOnWith K rho D) :
    LipschitzOnWith (delta⁻¹ * K) (fun x => value delta (rho x)) D := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  calc
    dist (value delta (rho x)) (value delta (rho y)) ≤
        ((delta⁻¹ : ℝ≥0) : ℝ) * dist (rho x) (rho y) :=
      (lipschitz hd).dist_le_mul _ _
    _ ≤ ((delta⁻¹ : ℝ≥0) : ℝ) * ((K : ℝ) * dist x y) :=
      mul_le_mul_of_nonneg_left (hrho.dist_le_mul x hx y hy) (by positivity)
    _ = ((delta⁻¹ * K : ℝ≥0) : ℝ) * dist x y := by
      rw [NNReal.coe_mul, mul_assoc]

theorem comp_hasH1Gradient (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hd : 0 < delta) (hrho : LipschitzOnWith K rho D) :
    HasH1Gradient D (fun x => value delta (rho x))
      (gradient (fun x => value delta (rho x))) :=
  LipschitzAnalysis.hasH1Gradient_of_lipschitzOn_bounded ho hb (comp_lipschitz hd hrho)

theorem comp_gradient_bound (ho : IsOpen D) (hd : 0 < delta)
    (hrho : LipschitzOnWith K rho D) {x : Space d} (hx : x ∈ D) :
    ‖gradient (fun x => value delta (rho x)) x‖ ≤
      ((delta⁻¹ * K : ℝ≥0) : ℝ) :=
  LipschitzAnalysis.norm_gradient_le_on ho (comp_lipschitz hd hrho) hx

theorem comp_gradient_zero_off_collar (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hc : Convex ℝ D) (hn : D.Nonempty) (hd : 0 < delta)
    (hrho : LipschitzOnWith K rho D) :
    ∀ᵐ x ∂volume.restrict D, rho x ≤ 1 - 2 * (delta : ℝ) →
      gradient (fun z => value delta (rho z)) x = 0 := by
  filter_upwards [(comp_hasH1Gradient ho hb hd hrho).zero_on_level ho hb hc hn 1]
    with x hx
  intro hr
  exact hx (eq_one hd hr)

end HotSpots.CollarCutoff

