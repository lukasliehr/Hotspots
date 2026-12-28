import HotSpots.Wings.Transport.BallCharacteristics
import HotSpots.Wings.Transport.WingFlowExplicit
import HotSpots.Wings.Transport.ActualWingTransportGlobal

/-! Identification of a Lipschitz wing limit from its actual transport
equation and entrance data, including the closed boundary. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Metric
open scoped Topology NNReal

namespace HotSpots.Wing
open Cylinder WeakTransport

theorem right_wing_characteristic_formula
    {n : ℕ} {c : ℝ} {R L m K LF Q : ℝ≥0}
    {F : Space (n + 1) → ℝ} {q : Space n → ℝ}
    (hR : 0 < (R : ℝ)) (hL : 0 < (L : ℝ)) (hm : 0 < (m : ℝ))
    (hb : LipschitzOnWith K
      (fun y : Space n => (radial c m y)⁻¹ • gradient (excessSum c) y)
      (closedBall 0 (R : ℝ)))
    (hrad : ∀ y ∈ closedBall (0 : Space n) (R : ℝ),
      0 ≤ inner ℝ y ((radial c m y)⁻¹ • gradient (excessSum c) y))
    (hq : LipschitzOnWith Q q (closedBall 0 (R : ℝ)))
    (hF : LipschitzOnWith LF F
      (closure (slab 4 (4 + (L : ℝ)) (ball (0 : Space n) (R : ℝ)))))
    (hentrance : ∀ y ∈ closedBall (0 : Space n) (R : ℝ),
      F (point n (4, y)) = q y)
    (htransport : ∀ᵐ x ∂volume.restrict
        (slab 4 (4 + (L : ℝ)) (ball (0 : Space n) (R : ℝ))),
      axial n (gradient F x) + ((axial n x - 4) / (m : ℝ) ^ 2) *
        (inner ℝ (gradient (excessSum c) (transverse n x))
          (transverse n (gradient F x)) / radial c m (transverse n x)) = 0) :
    ∀ z ∈ Icc 0 (L : ℝ), ∀ y ∈ closedBall (0 : Space n) (R : ℝ),
      F (point n (4 + z, y)) =
        q ((characteristicFlow hb (m : ℝ) (L : ℝ)).toFun
          (characteristicTime (m : ℝ) z) y) := by
  let D := slab 4 (4 + (L : ℝ)) (ball (0 : Space n) (R : ℝ))
  let a := shiftVector n 4
  let f := fun x => F (x + a)
  let G := fun x => gradient F (x + a)
  have htrans : Translation.domain a D =
      Cylinder.domain (L : ℝ) (ball (0 : Space n) (R : ℝ)) := by
    dsimp only [a, D]
    rw [translation_slab]
    congr 1
    ring
  have hmap : ∀ x ∈ closedBallCylinder n (L : ℝ) (R : ℝ), x + a ∈ closure D := by
    intro x hx
    have hxcl : x ∈ closure (Cylinder.domain (L : ℝ) (ball (0 : Space n) (R : ℝ))) := by
      rwa [closure_domain_ball hL hR]
    apply shift_mem_slab_closure 4 (4 + (L : ℝ)) _
    convert hxcl using 1 <;> congr 2 <;> ring
  have hf : LipschitzOnWith LF f (closedBallCylinder n (L : ℝ) (R : ℝ)) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    simpa only [f, dist_add_right] using hF.dist_le_mul (x + a) (hmap x hx)
      (y + a) (hmap y hy)
  have hweak : HasH1Gradient D F (gradient F) :=
    LipschitzAnalysis.hasH1Gradient_of_lipschitzOn_bounded
      (slab_open isOpen_ball) (slab_bounded isBounded_ball) (hF.mono subset_closure)
  have hweakshift : HasH1Gradient
      (Cylinder.domain (L : ℝ) (ball (0 : Space n) (R : ℝ))) f G := by
    simpa only [htrans, f, G] using hweak.translate a
  have hpde : ∀ᵐ x ∂volume.restrict
      (Cylinder.domain (L : ℝ) (ball (0 : Space n) (R : ℝ))),
      inner ℝ (characteristicField n (m : ℝ)
        (fun y => (radial c m y)⁻¹ • gradient (excessSum c) y) x) (G x) = 0 := by
    have ht := (Translation.preserving a D).quasiMeasurePreserving.ae htransport
    rw [htrans] at ht
    filter_upwards [ht] with x hx
    have hax : axial n (x + a) - 4 = axial n x := by
      simp [a, shiftVector, axial_apply, point_head]
    have htr : transverse n (x + a) = transverse n x := by
      change (coordinate n (x + point n (4, 0))).2 = (coordinate n x).2
      rw [map_add, coordinate_point]
      simp only [Prod.snd_add, add_zero]
    rw [hax, htr] at hx
    rw [inner_split]
    change 1 * axial n (G x) +
      inner ℝ ((axial n x / (m : ℝ) ^ 2) •
        ((radial c m (transverse n x))⁻¹ • gradient (excessSum c) (transverse n x)))
          (transverse n (G x)) = 0
    simp only [one_mul, real_inner_smul_left]
    convert hx using 1 <;> dsimp only [G] <;> ring
  have hentry : ∀ y ∈ closedBall (0 : Space n) (R : ℝ), f (point n (0, y)) = q y := by
    intro y hy
    simpa only [f, a, point_add_shift, zero_add] using hentrance y hy
  have heq := characteristic_formula_of_weak_gradient hR hL hm hb hrad hq hf hentry
    hweakshift hpde
  intro z hz y hy
  have h := heq (show point n (z, y) ∈ closedBallCylinder n (L : ℝ) (R : ℝ) from ⟨hz, hy⟩)
  rw [characteristicProfile_formula] at h
  simpa only [f, a, point_add_shift, add_comm z 4] using h

end HotSpots.Wing
