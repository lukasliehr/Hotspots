import HotSpots.Foundations.DetectorCommonCutoff
import HotSpots.Foundations.CoreTransverseColdHeat

/-! A single continuous transverse envelope controls the entire core and all clipped wings. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
open MeasureTheory Set Filter Metric
open scoped NNReal Topology
namespace HotSpots.CoreTransverse
open Cylinder WeightedSobolev CoreCold OrdinaryBallHeat
local instance envelopeCompact (n : ℕ) (R : ℝ) : CompactSpace (closure (ball (0 : Space n) R)) :=
  isCompact_iff_compactSpace.mp isBounded_ball.isCompact_closure
local instance envelopeFinite (n : ℕ) (R : ℝ) : IsFiniteMeasure (volume.restrict (ball (0 : Space n) R)) :=
  ⟨by simpa using isBounded_ball.measure_lt_top (μ := (volume : Measure (Space n)))⟩

theorem exists_common_envelope {astar δ D b : ℝ} (hstar : 0 < astar) (hδ : 0 < δ)
    (hD : 0 ≤ D) (hb : 2 ≤ b) (β : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop, ∀ hn : 0 < n,
      ∀ u : NormalizedCore hD (CoreMixed.detector_contDiff astar hδ) hb β hn,
      (∀ x ∈ Icc (0 : ℝ) 4, ∀ y ∈ closedBall (0 : Space n) (2 * Real.sqrt n),
        cold (Detector.testFunction astar δ hδ) (Detector.mixtureFloor (Detector.varianceLower δ) / 6)
          GaussianStatistics.baselineExcess y → u.value (point n (x, y)) < 1 / 10) →
      ∃ S : C(closure (GaussianBall.ouDomain n), ℝ),
        (∀ x, 0 ≤ S x) ∧
        (∀ x, fiberSup 4 u.value x.val ≤ S x) ∧
        (∀ (a : ℝ) (ha : a ∈ Icc astar 1), ∀ x,
          Clipping.onClosure hn (face hD (CoreMixed.detector_contDiff astar hδ) hb β hn u)
            ⟨hstar.le.trans ha.1, ha.2⟩ x ≤ S x) ∧
        (∀ t : ℝ, δ ≤ t → t ≤ 1 / 2 → ∀ x : closure (GaussianBall.ouDomain n),
          ‖x.val‖ = 2 * Real.sqrt n → heat hn (GaussianBall.radius_pos hn) t.toNNReal S x ≤ 1 / 10 + K / n) := by
  obtain ⟨K, hK, cutoff, hnonneg, hcover, hheat⟩ := Detector.common_cutoff hstar hδ
  refine ⟨18 + K, by linarith, ?_⟩
  filter_upwards [hheat] with n hheat
  intro hn u hcold
  let ψ := Detector.testFunction astar δ hδ
  let c := Detector.mixtureFloor (Detector.varianceLower δ) / 6
  let d := GaussianStatistics.baselineExcess
  let hψ := CoreMixed.detector_contDiff astar hδ
  let R := GaussianBall.radius n
  let Q : C(closure (GaussianBall.ouDomain n), ℝ) := ContinuousMap.const _ (R ^ 2) - normSquare
  let A := 9 / (4 * (n : ℝ))
  let S : C(closure (GaussianBall.ouDomain n), ℝ) := ContinuousMap.const _ (1 / 10) + A • Q + cutoff n
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hsq : R ^ 2 = 4 * n := gaussianBall_radius_squared n
  have hyclosed (x : closure (GaussianBall.ouDomain n)) : x.val ∈ closedBall (0 : Space n) R :=
    (closure_ball 0 (GaussianBall.radius_pos hn).ne').subset x.property
  have hQ (x : closure (GaussianBall.ouDomain n)) : 0 ≤ Q x := by
    change 0 ≤ R ^ 2 - ‖x.val‖ ^ 2
    rw [hsq]
    exact sub_nonneg.mpr (ball_norm_sq_le hn (hyclosed x))
  have hS (x : closure (GaussianBall.ouDomain n)) : S x = 1 / 10 + A * Q x + cutoff n x := rfl
  refine ⟨S, ?_, ?_, ?_, ?_⟩
  · intro x
    rw [hS]
    linarith only [mul_nonneg hA (hQ x), hnonneg n x]
  · intro x
    rcases cold_or_deficit hn ψ c d x.val with hx | hx
    · have hh := (maximum_cold hD hψ hb β hn u hcold x.property hx).le
      rw [hS]
      exact hh.trans (by linarith only [mul_nonneg hA (hQ x), hnonneg n x])
    · have hh := mul_le_mul_of_nonneg_left hx hA
      have he : A * (2 * (n : ℝ)) = 9 / 2 := by dsimp [A]; field_simp; ring
      rw [he] at hh
      have hqx : Q x = 4 * n - ‖x.val‖ ^ 2 := by change R ^ 2 - ‖x.val‖ ^ 2 = _; rw [hsq]
      rw [← hqx] at hh
      have hu := (maximum_bounds hD hψ hb β hn u x.property).2
      rw [hS]
      linarith only [hh, hu, hnonneg n x]
  · intro a ha x
    have ha01 : a ∈ Icc (0 : ℝ) 1 := ⟨hstar.le.trans ha.1, ha.2⟩
    by_cases ha3 : a ≤ 3 / 4
    · by_cases hx : Empirical.average ψ (Clipping.vector a x.val) < Detector.mixtureFloor (Detector.varianceLower δ) / 12
      · have hh := hcover n hn a ⟨ha.1, ha3⟩ x hx
        have hu := (face_bounds hD hψ hb β hn u (Clipping.closureMap hn ha01 x)).2
        change Clipping.onClosure hn (face hD hψ hb β hn u) ha01 x ≤ S x
        rw [hS]
        exact hu.trans (by linarith only [hh, mul_nonneg hA (hQ x)])
      · have hc : cold ψ c d (Clipping.vector a x.val) := by
          apply Or.inr ∘ Or.inl
          change c / 2 ≤ Empirical.average ψ (Clipping.vector a x.val)
          have he : c / 2 = Detector.mixtureFloor (Detector.varianceLower δ) / 12 := by dsimp [c]; ring
          rw [he]
          exact le_of_not_gt hx
        have hu := (clipped_face_cold hD hψ hb β hn u hcold ha01 x hc).le
        rw [hS]
        exact hu.trans (by linarith only [mul_nonneg hA (hQ x), hnonneg n x])
    · rcases clipped_cold_or_deficit hn ψ c d ⟨(lt_of_not_ge ha3).le, ha.2⟩ x.val with hx | hx
      · have hu := (clipped_face_cold hD hψ hb β hn u hcold ha01 x hx).le
        rw [hS]
        exact hu.trans (by linarith only [mul_nonneg hA (hQ x), hnonneg n x])
      · have hh := mul_le_mul_of_nonneg_left hx hA
        have he : A * (4 * (n : ℝ) / 9) = 1 := by dsimp [A]; field_simp
        rw [he] at hh
        have hqx : Q x = 4 * n - ‖x.val‖ ^ 2 := by change R ^ 2 - ‖x.val‖ ^ 2 = _; rw [hsq]
        rw [← hqx] at hh
        have hu := (face_bounds hD hψ hb β hn u (Clipping.closureMap hn ha01 x)).2
        change Clipping.onClosure hn (face hD hψ hb β hn u) ha01 x ≤ S x
        rw [hS]
        exact hu.trans (by linarith only [hh, hnonneg n x])
  · intro t ht ht1 x hx
    have hd := heat_deficit_eight hn (GaussianBall.radius_pos hn) hsq t.toNNReal x hx
    have hd' := mul_le_mul_of_nonneg_left hd hA
    have hh := hheat hn t ht ht1 x hx
    change heat hn (GaussianBall.radius_pos hn) t.toNNReal (ContinuousMap.const _ (1 / 10) + A • Q + cutoff n) x ≤ _
    rw [map_add, map_add, map_smul, ContinuousMap.add_apply, ContinuousMap.add_apply,
      ContinuousMap.smul_apply, smul_eq_mul]
    have hconst : heat hn (GaussianBall.radius_pos hn) t.toNNReal
        (ContinuousMap.const (closure (GaussianBall.ouDomain n)) (1 / 10)) x = 1 / 10 :=
      congrArg (fun f => f x) (heat_const hn (GaussianBall.radius_pos hn) t.toNNReal (1 / 10))
    rw [hconst]
    apply add_le_add (add_le_add le_rfl hd') hh |>.trans
    dsimp only [A]
    ring_nf
    exact le_rfl

end HotSpots.CoreTransverse
