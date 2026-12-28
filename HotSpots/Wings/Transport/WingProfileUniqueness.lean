import HotSpots.Wings.Transport.WingProfileIdentification
import HotSpots.Wings.Confinement.SlabTraceEstimates
import HotSpots.Wings.Confinement.WingSupAbsorption

/-! Core, reflection, and positive-wing values determine the entire closed
cylinder profile. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Metric
open scoped Topology NNReal

namespace HotSpots.Wing
open Cylinder

structure HasProfile {n : ℕ} (m : ℝ) (core : Space (n + 1) → ℝ)
    (right : ℝ → Space n → ℝ) (F : Space (n + 1) → ℝ) : Prop where
  core_eq : EqOn F core (closure (CorePotential.core n))
  odd : ∀ x ∈ closure (domain n m), F (reflection n x) = -F x
  right_eq : ∀ z ∈ Icc 0 (length m),
    ∀ y ∈ closedBall (0 : Space n) (2 * Real.sqrt n),
      F (point n (4 + z, y)) = right z y

theorem core_point_mem_closure {n : ℕ} (hn : 0 < n) {x : ℝ}
    (hx : x ∈ Icc (-4 : ℝ) 4) {y : Space n}
    (hy : y ∈ closedBall (0 : Space n) (2 * Real.sqrt n)) :
    point n (x, y) ∈ closure (CorePotential.core n) := by
  apply slab_point_mem_closure (by norm_num : (-4 : ℝ) < 4) hx
  rwa [closure_ball (0 : Space n) (ne_of_gt (CoreMarginal.radius_pos hn))]

theorem HasProfile.unique {n : ℕ} (hn : 0 < n) {m : ℝ}
    {core : Space (n + 1) → ℝ} {right : ℝ → Space n → ℝ}
    {F G : Space (n + 1) → ℝ} (hF : HasProfile m core right F)
    (hG : HasProfile m core right G) : EqOn F G (closure (domain n m)) := by
  intro x hx
  have hcoord := closure_slab_coordinates n (-4 - length m) (4 + length m)
    (2 * Real.sqrt n) hx
  change axial n x ∈ Icc (-4 - length m) (4 + length m) ∧
    transverse n x ∈ closedBall (0 : Space n) (2 * Real.sqrt n) at hcoord
  have hpoint : point n (axial n x, transverse n x) = x := point_coordinate n x
  by_cases hp : 4 ≤ axial n x
  · have hz : axial n x - 4 ∈ Icc 0 (length m) :=
      ⟨sub_nonneg.mpr hp, by linarith [hcoord.1.2]⟩
    have hx' : point n (4 + (axial n x - 4), transverse n x) = x := by
      simpa only [add_sub_cancel] using hpoint
    have h1 := hF.right_eq _ hz _ hcoord.2
    have h2 := hG.right_eq _ hz _ hcoord.2
    rw [hx'] at h1 h2
    exact h1.trans h2.symm
  · by_cases hm : axial n x ≤ -4
    · let z := -axial n x - 4
      have hz : z ∈ Icc 0 (length m) := by
        dsimp only [z]
        constructor <;> linarith [hcoord.1.1]
      have href : point n (4 + z, transverse n x) = reflection n x := by
        rw [reflection_apply]
        congr 1
        apply Prod.ext
        · change 4 + (-axial n x - 4) = -(axial n x)
          ring
        · rfl
      have h1 := hF.right_eq z hz _ hcoord.2
      have h2 := hG.right_eq z hz _ hcoord.2
      rw [href, hF.odd x hx] at h1
      rw [href, hG.odd x hx] at h2
      linarith
    · have hxcore : x ∈ closure (CorePotential.core n) := by
        rw [← hpoint]
        exact core_point_mem_closure hn ⟨by linarith, by linarith⟩ hcoord.2
      exact (hF.core_eq hxcore).trans (hG.core_eq hxcore).symm

theorem entrance_lipschitz {n : ℕ} (hn : 0 < n) {m : ℝ} (hm : 0 < m)
    {F core : Space (n + 1) → ℝ} {L : ℝ≥0}
    (hF : LipschitzOnWith L F (closure (domain n m)))
    (hcore : EqOn F core (closure (CorePotential.core n))) :
    LipschitzOnWith L (fun y => core (point n (4, y)))
      (closedBall (0 : Space n) (2 * Real.sqrt n)) := by
  have hmem (y : Space n) (hy : y ∈ closedBall (0 : Space n) (2 * Real.sqrt n)) :=
    core_point_mem_closure hn (right_mem_Icc.mpr (by norm_num : (-4 : ℝ) ≤ 4)) hy
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  rw [← hcore (hmem x hx), ← hcore (hmem y hy)]
  have h := hF.dist_le_mul _ (closure_mono (core_subset_domain hm) (hmem x hx))
    _ (closure_mono (core_subset_domain hm) (hmem y hy))
  have hd : dist (point n (4, x)) (point n (4, y)) = dist x y := by
    rw [dist_eq_norm, ← map_sub]
    simp only [Prod.mk_sub_mk, sub_self]
    rw [WeakTransport.point_zero_norm, dist_eq_norm]
  rwa [hd] at h

end HotSpots.Wing
