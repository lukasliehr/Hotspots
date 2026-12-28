import HotSpots.Wings.Confinement.WingMassTraces
import HotSpots.Wings.Confinement.SlabWingMass

/-! Exact mass-and-axial-energy estimate on the actual full right wing. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter Metric
open scoped NNReal

namespace HotSpots.Wing
open Cylinder WeightedSobolev

variable {n : ℕ} {c m : ℝ} (hc : 0 ≤ c) (hm : 0 < m)
  (hM : ∀ y : Space n, ‖y‖ ≤ 3 * Real.sqrt n → 4 * excessSum c y ≤ m ^ 2)
  (hn : 0 < n) {E : Space (n + 1) → ℝ} {K : ℝ≥0} (hE : LipschitzWith K E)

theorem right_wing_mass {ell C : ℝ} (hell : 0 < ell) (hC : 0 < C)
    (hcut : C / Real.sqrt ell < length m) (hEV : ConvexOn ℝ univ E)
    (he : ∀ z, E (reflection n z) = E z)
    (hP : ∀ z ∈ closure (CorePotential.core n), 0 ≤ E z)
    (hPure : ∀ x ∈ Icc (C / Real.sqrt ell) (length m),
      ∀ y ∈ closedBall (0 : Space n) (2 * Real.sqrt n),
        potential E c m ell (point n (4 + x, y)) = ell * x ^ 2 / (2 * radial c m y))
    (F : graph (weight hc hm hM hn hE ell)) :
    (∫ z in rightDomain n m, density E c m ell z * scalarMap (weight hc hm hM hn hE ell) F z ^ 2) ≤
      ((2 * C + 12) / Real.sqrt ell) * attachingMass hc hm hM hn hE ell true F +
      ((C ^ 2 + 12 * C + 2) / ell) *
        ∫ z in rightDomain n m, density E c m ell z * axial n (gradientMap (weight hc hm hM hn hE ell) F z) ^ 2 := by
  let W := weight hc hm hM hn hE ell
  let V := rightWeight hc hm hM hn hE ell
  let U := rightGraph hc hm hM hn hE ell F
  let B := ball (0 : Space n) (2 * Real.sqrt n)
  have hlen : (4 : ℝ) < 4 + length m := by linarith [length_pos hm]
  have hball : B.Nonempty := nonempty_ball.mpr (CoreMarginal.radius_pos hn)
  have hV : (fun z => (V.density z : ℝ)) =ᵐ[volume.restrict (rightDomain n m)] density E c m ell :=
    ae_restrict_of_ae_restrict_of_subset (right_subset_domain hm) (weight_density hc hm hM hn hE ell)
  have hattach : ∀ y ∈ B, density E c m ell (point n (4, y)) = coreDensity E (point n (4, y)) := by
    intro y hy
    have hz : point n (4, y) ∈ closure (CorePotential.core n) :=
      slab_point_mem_closure (by norm_num : (-4 : ℝ) < 4) ⟨by norm_num, le_rfl⟩ (subset_closure hy)
    exact density_core c m ell hz (hP _ hz)
  have htrace := rightGraph_trace hc hm hM hn hE ell F
  change weightedSlabTrace hlen isOpen_ball isBounded_ball (convex_ball 0 _) hball false V U =
    coreTrace hc hm hM hn hE ell true F at htrace
  have htrInt : IntegrableOn (fun y => density E c m ell (point n (4, y)) *
      weightedSlabTrace hlen isOpen_ball isBounded_ball (convex_ball 0 _) hball false V U y ^ 2) B := by
    rw [htrace]
    apply (coreTrace_integrable hc hm hM hn hE ell true F).congr
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with y hy
    exact congrArg (fun w : ℝ => w * coreTrace hc hm hM hn hE ell true F y ^ 2) (hattach y hy).symm
  have h := slab_wing_mass hlen isOpen_ball isBounded_ball (convex_ball 0 _) hball
    hC hell (by simpa only [add_sub_cancel_left] using hcut) (radial c m) ?_ (density E c m ell) V hV
    ?_ ?_ ?_ ?_ U htrInt
  · have hs : (∫ z in rightDomain n m, density E c m ell z * scalarMap V U z ^ 2) =
        ∫ z in rightDomain n m, density E c m ell z * scalarMap W F z ^ 2 := by
      apply integral_congr_ae
      exact (V.ae_iff.mp (restrictTo_scalar W V (right_subset_domain hm) F)).mono
        (fun z hz => congrArg (fun f : ℝ => density E c m ell z * f ^ 2) hz)
    have hg : (∫ z in rightDomain n m, density E c m ell z * axial n (gradientMap V U z) ^ 2) =
        ∫ z in rightDomain n m, density E c m ell z * axial n (gradientMap W F z) ^ 2 := by
      apply integral_congr_ae
      exact (V.ae_iff.mp (restrictTo_gradient W V (right_subset_domain hm) F)).mono
        (fun z hz => congrArg (fun g : Space (n + 1) => density E c m ell z * axial n g ^ 2) hz)
    have ht : (∫ y in B, density E c m ell (point n (4, y)) *
        weightedSlabTrace hlen isOpen_ball isBounded_ball (convex_ball 0 _) hball false V U y ^ 2) =
        attachingMass hc hm hM hn hE ell true F := by
      rw [htrace]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with y hy
      exact congrArg (fun w : ℝ => w * coreTrace hc hm hM hn hE ell true F y ^ 2) (hattach y hy)
    exact hs.symm.trans_le (h.trans_eq (congrArg₂ (fun t e : ℝ =>
      ((2 * C + 12) / Real.sqrt ell) * t + ((C ^ 2 + 12 * C + 2) / ell) * e) ht hg))
  · intro y hy
    have hyr := mem_ball_zero_iff.mp hy
    have hr := radial_bounds hc hm (hM y (by linarith [Real.sqrt_nonneg (n : ℝ)]))
    exact ⟨by linarith [hr.1], hr.2⟩
  · intro y hy
    apply (density_continuousOn_closure hc hm hM hn hE ell).comp
      ((point n).continuous.comp ((continuous_id.add_const 4).prodMk continuous_const)).continuousOn
    intro x hx
    apply closure_mono (right_subset_domain hm)
    change point n (x + 4, y) ∈ closure (rightDomain n m)
    exact slab_point_mem_closure hlen ⟨by linarith [hx.1], by linarith [hx.2]⟩ (subset_closure hy)
  · intro y _ x _
    exact (density_pos E c m ell _).le
  · intro y hy x hx z hz hxz
    apply Real.exp_le_exp.mpr
    apply neg_le_neg
    simpa only [add_comm] using (potential_fiber_bounds hc hm hM hEV he hell.le (ball_subset_closedBall hy)).1 hx.1 hz.1 hxz
  · intro y hy x hx
    have hx' : x ∈ Icc (C / Real.sqrt ell) (length m) := by simpa only [add_sub_cancel_left] using hx
    change Real.exp (-potential E c m ell (point n (x + 4, y))) = _
    rw [add_comm x 4, hPure x hx' y (ball_subset_closedBall hy)]
    congr 1
    ring

end HotSpots.Wing
