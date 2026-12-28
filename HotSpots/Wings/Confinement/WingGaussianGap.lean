import HotSpots.Wings.Confinement.GaussianSlabGap
import HotSpots.Wings.Confinement.WingDensity
import HotSpots.Sobolev.Compactness.WeightRestriction

/-! The Gaussian gap for the actual pure right-wing graph, with the actual
restricted wing weight and a single entrance threshold independent of stiffness. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter Metric
open scoped NNReal

namespace HotSpots.Wing

abbrev pureRightDomain (n : ℕ) (m a : ℝ) : Set (Space (n + 1)) :=
  Cylinder.slab (4 + a) (4 + length m) (ball 0 (2 * Real.sqrt n))

theorem pureRight_subset {n : ℕ} {m a : ℝ} (hm : 0 < m) (ha : 0 ≤ a) :
    pureRightDomain n m a ⊆ domain n m :=
  Cylinder.slab_mono (by linarith [length_pos hm]) le_rfl

variable {n : ℕ} {c m : ℝ} (hc : 0 ≤ c) (hm : 0 < m)
  (hM : ∀ y : Space n, ‖y‖ ≤ 3 * Real.sqrt n → 4 * excessSum c y ≤ m ^ 2)
  (hn : 0 < n) {E : Space (n + 1) → ℝ} {K : ℝ≥0} (hE : LipschitzWith K E)

def pureRightWeight (ell : ℝ) {a : ℝ} (ha : 0 ≤ a) : WeightedSobolev.Weight (pureRightDomain n m a) :=
  (weight hc hm hM hn hE ell).restrictDomain (pureRight_subset hm ha)

theorem pureRightWeight_density (ell : ℝ) {a : ℝ} (ha : 0 ≤ a) :
    (fun z => ((pureRightWeight hc hm hM hn hE ell ha).density z : ℝ))
      =ᵐ[volume.restrict (pureRightDomain n m a)] density E c m ell := by
  exact ae_restrict_of_ae_restrict_of_subset (pureRight_subset hm ha)
    (weight_density hc hm hM hn hE ell)

theorem pureRight_gap {ell a : ℝ} (hell : 0 < ell) (ha : 0 ≤ a) (haL : a < length m)
    (hPure : ∀ z ∈ Icc a (length m), ∀ y ∈ closedBall (0 : Space n) (2 * Real.sqrt n),
      potential E c m ell (Cylinder.point n (4 + z, y)) = ell * z ^ 2 / (2 * radial c m y))
    (u : WeightedSobolev.graph (pureRightWeight hc hm hM hn hE ell ha))
    (h0 : Cylinder.weightedSlabTrace (n := n) (B := ball (0 : Space n) (2 * Real.sqrt n))
      (by linarith : 4 + a < 4 + length m) isOpen_ball isBounded_ball
      (convex_ball 0 _) (nonempty_ball.mpr (CoreMarginal.radius_pos hn)) false
      (pureRightWeight hc hm hM hn hE ell ha) u = 0) :
    ell * ‖WeightedSobolev.scalarMap (pureRightWeight hc hm hM hn hE ell ha) u‖ ^ 2 ≤
      WeightedSobolev.energy (pureRightWeight hc hm hM hn hE ell ha) u u := by
  apply gaussian_slab_gap (by linarith : 4 + a < 4 + length m) (by linarith : (4 : ℝ) ≤ 4 + a) hell
    isOpen_ball isBounded_ball (convex_ball 0 _) (nonempty_ball.mpr (CoreMarginal.radius_pos hn))
    (radial c m) _ (pureRightWeight hc hm hM hn hE ell ha) _ u h0
  · intro y hy
    have hy2 := mem_ball_zero_iff.mp hy
    have hrad := radial_bounds hc hm (hM y (by linarith [Real.sqrt_nonneg (n : ℝ)]))
    exact ⟨lt_of_lt_of_le (by norm_num) hrad.1, hrad.2⟩
  · filter_upwards [pureRightWeight_density hc hm hM hn hE ell ha,
      ae_restrict_mem (Cylinder.slab_open isOpen_ball).measurableSet] with z hz hzD
    rw [hz]
    have hx : (Cylinder.coordinate n z).1 - 4 ∈ Icc a (length m) :=
      ⟨by linarith [hzD.1.1], by linarith [hzD.1.2]⟩
    have hp := hPure ((Cylinder.coordinate n z).1 - 4) hx
      (Cylinder.coordinate n z).2 (ball_subset_closedBall hzD.2)
    have he : Cylinder.point n (4 + ((Cylinder.coordinate n z).1 - 4), (Cylinder.coordinate n z).2) = z := by
      rw [show 4 + ((Cylinder.coordinate n z).1 - 4) = (Cylinder.coordinate n z).1 by ring]
      exact Cylinder.point_coordinate n z
    rw [he] at hp
    change Real.exp (-potential E c m ell z) = Real.exp _
    rw [hp]
    congr 1
    ring

theorem uniform_pureRight_gap (he : ∀ z, E (Cylinder.reflection n z) = E z) :
    ∃ C : ℝ, 0 < C ∧ ∀ ell : ℝ, 0 < ell → ∀ a : ℝ, ∀ ha : 0 ≤ a,
      ∀ haL : a < length m, C / Real.sqrt ell ≤ a →
      ∀ u : WeightedSobolev.graph (pureRightWeight hc hm hM hn hE ell ha),
        Cylinder.weightedSlabTrace (n := n) (B := ball (0 : Space n) (2 * Real.sqrt n))
          (by linarith : 4 + a < 4 + length m) isOpen_ball isBounded_ball
          (convex_ball 0 _) (nonempty_ball.mpr (CoreMarginal.radius_pos hn)) false
          (pureRightWeight hc hm hM hn hE ell ha) u = 0 →
        ell * ‖WeightedSobolev.scalarMap (pureRightWeight hc hm hM hn hE ell ha) u‖ ^ 2 ≤
          WeightedSobolev.energy (pureRightWeight hc hm hM hn hE ell ha) u u := by
  obtain ⟨C, hC, hPure⟩ := potential_pure_threshold hc hm hM hE.continuous he
  refine ⟨C, hC, ?_⟩
  intro ell hell a ha haL hCa u h0
  apply pureRight_gap hc hm hM hn hE hell ha haL _ u h0
  intro z hz y hy
  exact (hPure ell hell z ⟨hCa.trans hz.1, hz.2⟩ y hy).1

end HotSpots.Wing
