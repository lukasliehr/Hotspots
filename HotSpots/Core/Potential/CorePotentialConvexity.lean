import HotSpots.Core.Potential.CoreCurvatureAlgebra
import HotSpots.Core.Potential.ConvexityFromLines
import HotSpots.Sobolev.Cylinder.CylinderSlab

/-! Convexity of the actual core potential, as the maximum of two convex signed branches. -/

noncomputable section
set_option autoImplicit false
open Set Metric
open scoped ContDiff

namespace HotSpots.CorePotential

variable {n : ℕ}

def productDomain (n : ℕ) : Set (ℝ × Space n) :=
  Ioo (-5 : ℝ) 5 ×ˢ ball 0 (3 * Real.sqrt n)

def signed (ψ : ℝ → ℝ) (β d b D ε : ℝ) (p : ℝ × Space n) : ℝ :=
  ε * (CoreParameter.parameter ψ β d b p.2 * p.1) + D / n * p.1 ^ 2 + ‖p.2‖ ^ 2

def productPotential (ψ : ℝ → ℝ) (β d b D : ℝ) (p : ℝ × Space n) : ℝ :=
  CoreParameter.parameter ψ β d b p.2 * |p.1| + D / n * p.1 ^ 2 + ‖p.2‖ ^ 2

theorem signed_convex {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (β d : ℝ) {b D ε : ℝ} (hb : 2 ≤ b) (hε : |ε| ≤ 1)
    (hn : 0 < n) (hD : (CoreParameter.K₁ ψ β d b) ^ 2 / 2 ≤ D)
    (hN : 5 * CoreParameter.K₂ ψ β d b ≤ (n : ℝ)) :
    ConvexOn ℝ (productDomain n) (signed ψ β d b D ε) := by
  have hK₁ : 0 ≤ CoreParameter.K₁ ψ β d b := by
    unfold CoreParameter.K₁ CoreParameter.firstConstant
    exact mul_nonneg (mul_nonneg (sub_nonneg.mpr hb) (NNReal.coe_nonneg _)) (Real.sqrt_nonneg _)
  have hK₂ : 0 ≤ CoreParameter.K₂ ψ β d b := by
    unfold CoreParameter.K₂ CoreParameter.secondConstant
    apply mul_nonneg (sub_nonneg.mpr hb)
    positivity
  have hscale := scaled_curvature_conditions hn hD hN
  apply convexOn_of_affine_segments ((convex_Ioo (-5 : ℝ) 5).prod (convex_ball 0 _))
  intro p _ w hpath
  let q : ℝ → ℝ := fun t => CoreParameter.parameter ψ β d b (CoreStatistics.line p.2 w.2 t)
  have hq := CoreParameter.cutoff_line_bounds hψ hc β d hb hn p.2 w.2
  have hq₁ : ContDiff ℝ 1 q := hq.1
  have he : (fun t => signed ψ β d b D ε (p + t • w)) = curve q ε D p.1 w.1 p.2 w.2 := rfl
  rw [he]
  have hpiece (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (hs : t ∉ CoreStatistics.badTimes p.2 w.2) :
      DifferentiableAt ℝ (deriv (curve q ε D p.1 w.1 p.2 w.2)) t ∧
        0 ≤ deriv (deriv (curve q ε D p.1 w.1 p.2 w.2)) t := by
    have hmem := hpath t ht
    have hy : ‖CoreStatistics.line p.2 w.2 t‖ ≤ 3 * Real.sqrt n :=
      (mem_ball_zero_iff.mp hmem.2).le
    have hx : |p.1 + t * w.1| ≤ 5 := (abs_lt.mpr hmem.1).le
    have hbounds := (hq.2 t hs).2 hy
    have hder := curve_second_hasDerivAt (hq₁.differentiable one_ne_zero) ε D p.1 w.1 p.2 w.2
      hbounds.2.1
    refine ⟨hder.differentiableAt, ?_⟩
    rw [hder.deriv]
    have hh := curvature_nonneg (α := w.1) hε hx
      (div_nonneg hK₁ (Real.sqrt_nonneg n)) (div_nonneg hK₂ (Nat.cast_nonneg n))
      (norm_nonneg w.2) hbounds.1 hbounds.2.2 hscale.1 hscale.2
    convert hh using 1
    unfold curveSecond
    ring
  exact convexOn_of_second_nonneg_off_finset (convex_Icc (0 : ℝ) 1)
    (CoreStatistics.badTimes p.2 w.2) (curve_contDiff hq₁ ε D p.1 w.1 p.2 w.2)
    (fun t ht hs => (hpiece t ht hs).1) (fun t ht hs => (hpiece t ht hs).2)

theorem productPotential_eq_max (ψ : ℝ → ℝ) (β d : ℝ) {b : ℝ} (hb : 2 ≤ b)
    (D : ℝ) (p : ℝ × Space n) :
    productPotential ψ β d b D p = max (signed ψ β d b D 1 p) (signed ψ β d b D (-1) p) := by
  have ha : 0 ≤ CoreParameter.parameter ψ β d b p.2 :=
    (by norm_num : (0 : ℝ) ≤ 2).trans (CoreParameter.mem_Icc ψ β d hb p.2).1
  by_cases hx : 0 ≤ p.1
  · have hax := mul_nonneg ha hx
    rw [max_eq_left (by unfold signed; nlinarith), productPotential, abs_of_nonneg hx]
    simp [signed]
  · have hax := mul_nonpos_of_nonneg_of_nonpos ha (le_of_not_ge hx)
    rw [max_eq_right (by unfold signed; nlinarith), productPotential, abs_of_nonpos (le_of_not_ge hx)]
    simp [signed]

theorem product_convex {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (β d : ℝ) {b D : ℝ} (hb : 2 ≤ b) (hn : 0 < n)
    (hD : (CoreParameter.K₁ ψ β d b) ^ 2 / 2 ≤ D)
    (hN : 5 * CoreParameter.K₂ ψ β d b ≤ (n : ℝ)) :
    ConvexOn ℝ (productDomain n) (productPotential ψ β d b D) := by
  have hpos := signed_convex hψ hc β d hb (by norm_num : |(1 : ℝ)| ≤ 1) hn hD hN
  have hneg := signed_convex hψ hc β d hb (by norm_num : |(-1 : ℝ)| ≤ 1) hn hD hN
  have he : productPotential (n := n) ψ β d b D =
      signed ψ β d b D 1 ⊔ signed ψ β d b D (-1) := by
    funext p
    exact productPotential_eq_max ψ β d hb D p
  rw [he]
  exact hpos.sup hneg

def potential (ψ : ℝ → ℝ) (β d b D : ℝ) (z : Space (n + 1)) : ℝ :=
  productPotential ψ β d b D (Cylinder.coordinate n z)

def neighborhood (n : ℕ) : Set (Space (n + 1)) :=
  Cylinder.slab (-5) 5 (ball 0 (3 * Real.sqrt n))

theorem convex {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (β d : ℝ) {b D : ℝ} (hb : 2 ≤ b) (hn : 0 < n)
    (hD : (CoreParameter.K₁ ψ β d b) ^ 2 / 2 ≤ D)
    (hN : 5 * CoreParameter.K₂ ψ β d b ≤ (n : ℝ)) :
    ConvexOn ℝ (neighborhood n) (potential ψ β d b D) :=
  (product_convex hψ hc β d hb hn hD hN).comp_linearMap (Cylinder.coordinate n).toLinearMap

end HotSpots.CorePotential
