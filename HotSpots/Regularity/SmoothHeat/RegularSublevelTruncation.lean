import HotSpots.Regularity.Elliptic.RegularSublevelAtlas
import HotSpots.Regularity.Extension.FiniteDomainCkExtension
import HotSpots.Regularity.SmoothHeat.WeakArraySobolevOperator
import HotSpots.Regularity.Elliptic.WeakArrayClosedGraphLift
import HotSpots.Sobolev.Calculus.WeakTruncation

/-! The actual chart extension transfers truncation from an ambient ball
to every bounded regular sublevel, without a convexity assumption. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 200000
open MeasureTheory Set Filter
open scoped Topology ContDiff

namespace HotSpots
variable {n : ℕ} {q f : Space (n + 1) → ℝ} {c : ℝ}
  {G : Space (n + 1) → Space (n + 1)}

theorem exists_regular_sublevel_h1_extension_operator (hq : ContDiff ℝ ∞ q)
    (hb : Bornology.IsBounded {y | q y < c}) (hr : ∀ x, q x = c → gradient q x ≠ 0) :
    ∃ E : Sobolev.graph {y | q y < c} →L[ℝ] Sobolev.graph (univ : Set (Space (n + 1))),
      ∀ u, Sobolev.scalarMap univ (E u) =ᵐ[volume.restrict {y | q y < c}]
        Sobolev.scalarMap {y | q y < c} u := by
  let D := {y | q y < c}
  have hD : IsOpen D := isOpen_lt hq.continuous continuous_const
  have ha (u : Sobolev.graph D) : ∃ A : WeakArray.graph D 1,
      WeakArray.scalarMap D 1 A = Sobolev.scalarMap D u := by
    obtain ⟨A, hs, _⟩ := WeakArray.exists_one_array u
    exact ⟨A, hs⟩
  let P := WeakArray.liftL hD (Sobolev.scalarMap D) ha
  obtain ⟨k, ⟨C₀⟩⟩ := exists_regular_sublevel_atlas hq hb hr
  let C := C₀.extensionCover
  obtain ⟨φ, hφ, _, hone⟩ := exists_finite_smooth_partition hb.isCompact_closure
    C.patch C.patch_open C.patch_bounded C.cover
  obtain ⟨E⟩ := C.local_extensions (m := 1)
  let B := (WeakArray.chartAssembly E φ).comp ((C.localize hD hb 1).comp P)
  refine ⟨(WeakArray.toSobolev isOpen_univ (le_refl 1)).comp B, ?_⟩
  intro u
  change Sobolev.scalarMap univ (WeakArray.toSobolev isOpen_univ (le_refl 1) (B u)) =ᵐ[_] _
  rw [WeakArray.toSobolev_scalar]
  have he := WeakArray.chartAssembly_agreement hD E C.patch_open C.patch_inside φ hφ
    (fun x hx => hone x (subset_closure hx)) (C.localize hD hb 1 (P u))
    (C.represents_on_patch _ (C.localize_represents hD hb (P u)))
  simpa only [B, ContinuousLinearMap.comp_apply, P, WeakArray.liftL_scalar] using! he

theorem regular_sublevel_h1_extension (hq : ContDiff ℝ ∞ q)
    (hb : Bornology.IsBounded {y | q y < c}) (hr : ∀ x, q x = c → gradient q x ≠ 0)
    (hf : HasH1Gradient {y | q y < c} f G) :
    ∃ (F : Space (n + 1) → ℝ) (H : Space (n + 1) → Space (n + 1)),
      HasH1Gradient univ F H ∧ F =ᵐ[volume.restrict {y | q y < c}] f ∧
        H =ᵐ[volume.restrict {y | q y < c}] G := by
  let D := {y | q y < c}
  have hD : IsOpen D := isOpen_lt hq.continuous continuous_const
  obtain ⟨E, hE⟩ := exists_regular_sublevel_h1_extension_operator hq hb hr
  let v := E (Sobolev.ofHasH1Gradient hf)
  have hs : Sobolev.scalarMap univ v =ᵐ[volume.restrict D] f := by
    exact (hE _).trans (Sobolev.scalar_ofHasH1Gradient hf)
  have hv := Sobolev.hasH1Gradient v
  refine ⟨Sobolev.scalarMap univ v, Sobolev.gradientMap univ v, hv, hs, ?_⟩
  exact ((hv.restrict (subset_univ D)).congr hs EventuallyEq.rfl).unique hf hD

theorem HasH1Gradient.regular_sublevel_negative_part (hq : ContDiff ℝ ∞ q)
    (hb : Bornology.IsBounded {y | q y < c}) (hr : ∀ x, q x = c → gradient q x ≠ 0)
    (hf : HasH1Gradient {y | q y < c} f G) :
    HasH1Gradient {y | q y < c} (fun x => max (-f x) 0)
      (fun x => if f x < 0 then -G x else 0) := by
  obtain ⟨F, H, hext, heF, heH⟩ := regular_sublevel_h1_extension hq hb hr hf
  obtain ⟨R, hR⟩ := hb.subset_ball (0 : Space (n + 1))
  let S := max R 1
  have hS : 0 < S := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) (le_max_right _ _)
  have hDS : {y | q y < c} ⊆ Metric.ball 0 S :=
    hR.trans (Metric.ball_subset_ball (le_max_left _ _))
  have hball := hext.restrict (subset_univ (Metric.ball (0 : Space (n + 1)) S))
  have hneg := hball.negative_part Metric.isOpen_ball Metric.isBounded_ball
    (convex_ball _ _) ⟨0, Metric.mem_ball_self hS⟩
  apply (hneg.restrict hDS).congr
  · filter_upwards [heF] with x hx
    rw [hx]
  · filter_upwards [heF, heH] with x hx hG
    rw [hx, hG]

end HotSpots
