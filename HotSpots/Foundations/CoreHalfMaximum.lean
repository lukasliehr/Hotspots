import HotSpots.Foundations.WingProfileUniqueness
import HotSpots.Foundations.OddEigenfunctionNormalization

/-! For a positive odd core, the full absolute maximum is its positive-half maximum. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open MeasureTheory Set Filter Metric
namespace HotSpots.CoreCold
open Cylinder WeakTransport

theorem full_abs_max_eq_half_max {n : ℕ} (hn : 0 < n) {f : Space (n + 1) → ℝ}
    (hcont : ContinuousOn f (closure (CorePotential.core n)))
    (hodd : ∀ z ∈ closure (CorePotential.core n), f (reflection n z) = -f z)
    (hpos : ∀ z ∈ closure (domain 4 (ball (0 : Space n) (2 * Real.sqrt n))), 0 ≤ f z) :
    maxOn (closure (CorePotential.core n)) (fun z => |f z|) =
      maxOn (closure (domain 4 (ball (0 : Space n) (2 * Real.sqrt n)))) f := by
  let H := closure (domain 4 (ball (0 : Space n) (2 * Real.sqrt n)))
  let C := closure (CorePotential.core n)
  have hsub : H ⊆ C := closure_mono
    (slab_mono (a := 0) (b := 4) (c := -4) (e := 4) (by norm_num) le_rfl)
  have hhc : IsCompact H := (domain_bounded isBounded_ball).isCompact_closure
  have hhn : H.Nonempty := (domain_nonempty IntervalBaseline.length_pos
    (nonempty_ball.mpr (ProductGaussian.core_radius_pos hn))).mono subset_closure
  have hcc : IsCompact C := (slab_bounded isBounded_ball).isCompact_closure
  have hcn : C.Nonempty := hhn.mono hsub
  have hhalf := StatementAudit.maxOn_isLUB hhc hhn (hcont.mono hsub)
  have hfull := StatementAudit.maxOn_isLUB hcc hcn hcont.abs
  have hp {x : Space (n + 1)} (hx : x ∈ C) (ha : 0 ≤ axial n x) : x ∈ H := by
    have hh := Wing.closure_slab_coordinates n (-4) 4 (2 * Real.sqrt n) hx
    have hx' : point n (axial n x, transverse n x) ∈ H := by
      apply slab_point_mem_closure IntervalBaseline.length_pos ⟨ha, hh.1.2⟩
      rw [closure_ball (0 : Space n) (ProductGaussian.core_radius_pos hn).ne']
      exact hh.2
    exact point_coordinate n x ▸ hx'
  apply le_antisymm
  · apply hfull.2
    rintro _ ⟨x, hx, rfl⟩
    change |f x| ≤ maxOn H f
    by_cases ha : 0 ≤ axial n x
    · have hxH := hp hx ha
      rw [abs_of_nonneg (hpos x hxH)]
      exact hhalf.1 ⟨x, hxH, rfl⟩
    · have hr : reflection n x ∈ C := reflection_maps_closure_symmetric_slab hx
      have haR : 0 ≤ axial n (reflection n x) := by
        rw [axial_reflection]
        linarith
      have hxH := hp hr haR
      have he := hodd x hx
      have hz := hpos _ hxH
      have hab : |f x| = f (reflection n x) := by rw [he] at hz ⊢; rw [abs_of_nonpos (by linarith)]
      rw [hab]
      exact hhalf.1 ⟨_, hxH, rfl⟩
  · apply hhalf.2
    rintro _ ⟨x, hx, rfl⟩
    exact (le_abs_self _).trans (hfull.1 ⟨x, hsub hx, rfl⟩)

end HotSpots.CoreCold
