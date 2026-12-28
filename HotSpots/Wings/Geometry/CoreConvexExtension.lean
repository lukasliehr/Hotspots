import HotSpots.Heat.Approximation.CompactConvexExtension
import HotSpots.Core.SpectralGap.CoreSpectralDischarge

/-! The compact minimization extension applied to the actual closed core. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open Set Filter Metric
open scoped NNReal ContDiff

namespace HotSpots.CorePotential

theorem reflection_core_closure (n : ℕ) :
    MapsTo (Cylinder.reflection n) (closure (core n)) (closure (core n)) := by
  have h : MapsTo (Cylinder.reflection n) (core n) (core n) := by
    intro z hz
    change z ∈ Cylinder.reflection n ⁻¹' core n
    rw [core, Cylinder.reflection_symmetric_slab]
    exact hz
  exact h.closure (Cylinder.reflection n).continuous

theorem potential_reflection {n : ℕ} (ψ : ℝ → ℝ) (β d b D : ℝ) (z : Space (n + 1)) :
    potential ψ β d b D (Cylinder.reflection n z) = potential ψ β d b D z := by
  rw [Cylinder.reflection_apply]
  simpa only [Prod.mk.eta, Cylinder.point_coordinate] using
    even ψ β d b D (Cylinder.coordinate n z).1 (Cylinder.coordinate n z).2

variable {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hcompact : HasCompactSupport ψ)
  (β d : ℝ) {b D : ℝ} (hb : 2 ≤ b)

include hψ hcompact hb in
theorem core_extension {n : ℕ} (hn : 0 < n)
    (hD : (CoreParameter.K₁ ψ β d b) ^ 2 / 2 < D)
    (hN : 5 * CoreParameter.K₂ ψ β d b ≤ (n : ℝ)) :
    ∃ L : ℝ≥0, ∃ E : Space (n + 1) → ℝ,
      LipschitzWith L E ∧ ConvexOn ℝ univ E ∧
      (∀ z ∈ closure (core n), E z = potential ψ β d b D z) ∧
      (∀ z, E (Cylinder.reflection n z) = E z) ∧
      ∀ S : Set (Space (n + 1)), Bornology.IsBounded S → ∃ c : ℝ, ∀ z ∈ S, 1 ≤ E z + c := by
  have hp := core_contract hψ hcompact β d hb hn hD hN
  obtain ⟨L, hL⟩ := hp.2.2.2.2.1
  have hLip := hL.mono hp.2.2.1
  have hc : IsCompact (closure (core n)) := (Cylinder.slab_bounded isBounded_ball).isCompact_closure
  have hnK : (closure (core n)).Nonempty :=
    (Cylinder.slab_nonempty (by norm_num : (-4 : ℝ) < 4)
      (nonempty_ball.mpr (CoreMarginal.radius_pos hn))).closure
  have hconvK : Convex ℝ (closure (core n)) := (Cylinder.slab_convex (convex_ball _ _)).closure
  let E := CompactExtension.extension hc hnK hLip
  refine ⟨L, E, CompactExtension.extension_lipschitz hc hnK hLip,
    CompactExtension.extension_convex hc hnK hLip (hp.2.2.2.1.subset hp.2.2.1 hconvK),
    fun z hz => CompactExtension.extension_eq hc hnK hLip hz, ?_, ?_⟩
  · intro z
    exact CompactExtension.extension_reflection hc hnK hLip (Cylinder.reflection n).toLinearIsometry
      (Cylinder.reflection_involutive n) (reflection_core_closure n)
      (fun a _ => potential_reflection ψ β d b D a) z
  · intro S hS
    exact CompactExtension.extension_shift_bound hc hnK hLip hS

include hψ hcompact hb in
theorem eventual_core_extension (hD : (CoreParameter.K₁ ψ β d b) ^ 2 / 2 < D) :
    ∀ᶠ n in atTop, ∀ _hn : 0 < n,
      ∃ L : ℝ≥0, ∃ E : Space (n + 1) → ℝ,
        LipschitzWith L E ∧ ConvexOn ℝ univ E ∧
        (∀ z ∈ closure (core n), E z = potential ψ β d b D z) ∧
        (∀ z, E (Cylinder.reflection n z) = E z) ∧
        ∀ S : Set (Space (n + 1)), Bornology.IsBounded S → ∃ c : ℝ, ∀ z ∈ S, 1 ≤ E z + c := by
  have hdim : ∀ᶠ n : ℕ in atTop, 5 * CoreParameter.K₂ ψ β d b ≤ (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [hdim] with n hN
  intro hn
  exact core_extension hψ hcompact β d hb hn hD hN

end HotSpots.CorePotential
