import HotSpots.Wings.SpectralLimit.WingCoreRestriction
import HotSpots.Spectrum.Forms.ConvexNeumannSpectrum

/-! Bounded probability data give compactness of actual fixed-core restrictions. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter Metric
open scoped NNReal Topology

namespace HotSpots.Wing
open Cylinder WeightedSobolev

variable {n : ℕ} {c m : ℝ} (hc : 0 ≤ c) (hm : 0 < m)
  (hM : ∀ y : Space n, ‖y‖ ≤ 3 * Real.sqrt n → 4 * excessSum c y ≤ m ^ 2)
  (hn : 0 < n) {E : Space (n + 1) → ℝ} {K : ℝ≥0} (hE : LipschitzWith K E)
  (V : Weight (CorePotential.core n))

theorem coreRestrictions_bounded {a : ℝ} (ha : 0 < a)
    (hscale : coreDensity E =ᵐ[volume.restrict (CorePotential.core n)] (fun z => a * (V.density z : ℝ)))
    (he : ∀ z, E (reflection n z) = E z) (hP : ∀ z ∈ CorePotential.core n, 0 ≤ E z)
    (e : ℕ → ℝ) (heℓ : Tendsto e atTop atTop)
    (F : ∀ j, graph (weight hc hm hM hn hE (e j))) {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ j,
      (∫ z, scalarMap (weight hc hm hM hn hE (e j)) (F j) z ^ 2 ∂probability hc hm hM hn hE (e j)) ≤ B ∧
      (∫ z, ‖gradientMap (weight hc hm hM hn hE (e j)) (F j) z‖ ^ 2 ∂probability hc hm hM hn hE (e j)) ≤ B) :
    ∃ R : ℝ, ∀ j, ‖coreRestriction hc hm hM hn hE V (e j) (F j)‖ ≤ R := by
  have hZ := (normalization_tendsto hc hm hM hn hE he hP).comp heℓ
  obtain ⟨M, hMZ⟩ := (Metric.isBounded_range_of_tendsto (fun j => normalization E c m (e j)) hZ).exists_norm_le
  have hZle (j : ℕ) : normalization E c m (e j) ≤ M :=
    (le_abs_self _).trans (hMZ _ (mem_range_self j))
  refine ⟨Real.sqrt ((2 * B * M) / a), ?_⟩
  intro j
  have hZp := normalization_pos hc hm hM hn hE (e j)
  have hs : scalarMass hc hm hM hn hE (e j) (F j) (domain n m) ≤ B * M := by
    have h := (hbound j).1
    rw [probability_integral] at h
    exact ((div_le_iff₀ hZp).mp h).trans (mul_le_mul_of_nonneg_left (hZle j) hB)
  have hg : gradientEnergyOn hc hm hM hn hE (e j) (F j) (domain n m) ≤ B * M := by
    have h := (hbound j).2
    rw [probability_integral] at h
    exact ((div_le_iff₀ hZp).mp h).trans (mul_le_mul_of_nonneg_left (hZle j) hB)
  have hsq : ‖coreRestriction hc hm hM hn hE V (e j) (F j)‖ ^ 2 ≤ (2 * B * M) / a :=
    (coreRestriction_norm_bound hc hm hM hn hE V (e j) ha hscale hP (F j)).trans
      (div_le_div_of_nonneg_right (by linarith) ha.le)
  have hnonneg := (sq_nonneg ‖coreRestriction hc hm hM hn hE V (e j) (F j)‖).trans hsq
  apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
  rwa [Real.sq_sqrt hnonneg]

theorem core_compactness {a : ℝ} (ha : 0 < a)
    (hscale : coreDensity E =ᵐ[volume.restrict (CorePotential.core n)] (fun z => a * (V.density z : ℝ)))
    (he : ∀ z, E (reflection n z) = E z) (hP : ∀ z ∈ CorePotential.core n, 0 ≤ E z)
    (e : ℕ → ℝ) (heℓ : Tendsto e atTop atTop)
    (F : ∀ j, graph (weight hc hm hM hn hE (e j))) {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ j,
      (∫ z, scalarMap (weight hc hm hM hn hE (e j)) (F j) z ^ 2 ∂probability hc hm hM hn hE (e j)) ≤ B ∧
      (∫ z, ‖gradientMap (weight hc hm hM hn hE (e j)) (F j) z‖ ^ 2 ∂probability hc hm hM hn hE (e j)) ≤ B) :
    ∃ u : graph V, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun j => scalarMap V (coreRestriction hc hm hM hn hE V (e (φ j)) (F (φ j)))) atTop (𝓝 (scalarMap V u)) ∧
      Tendsto (fun j => energy V (coreRestriction hc hm hM hn hE V (e (φ j)) (F (φ j)))
        (coreRestriction hc hm hM hn hE V (e (φ j)) (F (φ j)))) atTop
        (𝓝 (liminf (fun j => energy V (coreRestriction hc hm hM hn hE V (e j) (F j))
          (coreRestriction hc hm hM hn hE V (e j) (F j))) atTop)) ∧
      energy V u u ≤ liminf (fun j => energy V (coreRestriction hc hm hM hn hE V (e j) (F j))
        (coreRestriction hc hm hM hn hE V (e j) (F j))) atTop := by
  obtain ⟨R, hR⟩ := coreRestrictions_bounded hc hm hM hn hE V ha hscale he hP e heℓ F hB hbound
  have h := Variational.compact_scalar_subsequence (scalarMap V) (scalarMap_norm_le_one V)
    (scalarMap_injective V (slab_open isOpen_ball))
    (scalarMap_isCompactOperator V (slab_open isOpen_ball) (slab_bounded isBounded_ball) (slab_convex (convex_ball 0 _)))
    (convexSpectrum V (Nat.succ_pos n) (slab_open isOpen_ball) (slab_bounded isBounded_ball)
      (slab_convex (convex_ball 0 _)) (slab_nonempty (by norm_num : (-4 : ℝ) < 4)
        (nonempty_ball.mpr (CoreMarginal.radius_pos hn))))
    (fun j => coreRestriction hc hm hM hn hE V (e j) (F j)) hR
  simpa only [variational_energy] using h

end HotSpots.Wing
