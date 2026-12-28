import HotSpots.Wings.Confinement.WingSmoothRayleigh
import HotSpots.Wings.Confinement.WingScaledCoreMoments
import HotSpots.Wings.Confinement.CylinderOddSmoothDensity

/-! The actual wing upper spectral limit, obtained from two successive limits. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter Metric
open scoped NNReal ContDiff Topology

namespace HotSpots.Wing
open Cylinder WeightedSobolev

variable {n : ℕ} {c m : ℝ} (hc : 0 ≤ c) (hm : 0 < m)
  (hM : ∀ y : Space n, ‖y‖ ≤ 3 * Real.sqrt n → 4 * excessSum c y ≤ m ^ 2)
  (hn : 0 < n) {E : Space (n + 1) → ℝ} {K : ℝ≥0} (hE : LipschitzWith K E)

theorem firstValue_eventually_lt_core (he : ∀ z, E (reflection n z) = E z)
    (hP : ∀ z ∈ CorePotential.core n, 0 ≤ E z)
    (V : Weight (CorePotential.core n))
    (hsym : (fun z => V.density (reflection n z)) =ᵐ[volume.restrict (CorePotential.core n)] V.density)
    {a lam : ℝ} (ha : 0 < a)
    (hscale : coreDensity E =ᵐ[volume.restrict (CorePotential.core n)] (fun z => a * (V.density z : ℝ)))
    (u : graph V) (hu : IsFormEigenfunction V lam u)
    (hodd : weightedGraphReflection V hsym u = -u) {eps : ℝ} (heps : 0 < eps) :
    ∀ᶠ ell : ℝ in atTop, firstValue hc hm hM hn hE ell < lam + eps := by
  obtain ⟨f, hf, hcomp, hoddF, ht⟩ := exists_odd_smooth_approximation V hsym
    (by norm_num : (0 : ℝ) < 4) isOpen_ball isBounded_ball (convex_ball 0 _)
    (nonempty_ball.mpr (CoreMarginal.radius_pos hn)) u hodd
  have hquot := (rayleigh_tendsto V ht hu).eventually (gt_mem_nhds (lt_add_of_pos_right lam (half_pos heps)))
  have hnorm := ((((scalarMap V).continuous.tendsto u).comp ht).norm).eventually
    (lt_mem_nhds (norm_pos_iff.mpr hu.1))
  obtain ⟨j, hjquot, hjnorm⟩ := (hquot.and hnorm).exists
  have hpos : 0 < ∫ z in CorePotential.core n, coreDensity E z * f j z ^ 2 := by
    rw [core_scaled_square V hscale (hasH1Gradient_test (hf j) (hcomp j))]
    exact mul_pos ha (sq_pos_of_pos hjnorm)
  have htest := firstValue_eventually_lt_test hc hm hM hn hE he hP (hf j) (hcomp j) (hoddF j) hpos (half_pos heps)
  have hq := core_scaled_rayleigh V hscale ha (hasH1Gradient_test (hf j) (hcomp j))
  filter_upwards [htest] with ell hell
  rw [hq] at hell
  have hsmall : energy V (ofHasH1Gradient V (hasH1Gradient_test (hf j) (hcomp j)))
      (ofHasH1Gradient V (hasH1Gradient_test (hf j) (hcomp j))) /
      ‖scalarMap V (ofHasH1Gradient V (hasH1Gradient_test (hf j) (hcomp j)))‖ ^ 2 < lam + eps / 2 := hjquot
  have hsum := add_lt_add_right hsmall (eps / 2)
  have hfinal : firstValue hc hm hM hn hE ell < eps / 2 + (lam + eps / 2) :=
    hell.trans (by simpa only [add_comm] using hsum)
  convert hfinal using 1
  ring

theorem odd_rayleigh_upper (he : ∀ z, E (reflection n z) = E z)
    (hP : ∀ z ∈ CorePotential.core n, 0 ≤ E z)
    (V : Weight (CorePotential.core n))
    (hsym : (fun z => V.density (reflection n z)) =ᵐ[volume.restrict (CorePotential.core n)] V.density)
    {a lam : ℝ} (ha : 0 < a)
    (hscale : coreDensity E =ᵐ[volume.restrict (CorePotential.core n)] (fun z => a * (V.density z : ℝ)))
    (u : graph V) (hu : IsFormEigenfunction V lam u)
    (hodd : weightedGraphReflection V hsym u = -u) :
    limsup (firstValue hc hm hM hn hE) atTop ≤ lam ∧
      (∀ᶠ ell : ℝ in atTop, firstValue hc hm hM hn hE ell ≤ lam + 1) := by
  have htail (eps : ℝ) (heps : 0 < eps) :=
    firstValue_eventually_lt_core hc hm hM hn hE he hP V hsym ha hscale u hu hodd heps
  refine ⟨?_, (htail 1 (by norm_num : (0 : ℝ) < 1)).mono fun _ h => h.le⟩
  apply le_of_forall_pos_le_add
  intro eps heps
  exact limsup_le_of_le (isCoboundedUnder_le_of_le atTop (fun ell => (firstValue_pos hc hm hM hn hE ell).le))
    ((htail eps heps).mono fun _ h => h.le)

end HotSpots.Wing
