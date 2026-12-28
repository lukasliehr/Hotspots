import HotSpots.Heat.Gradient.BernsteinBoundary
import HotSpots.Heat.Gradient.ConvexParabolicComparison

/-! Hypotheses for an explicitly supplied positive-time smooth Neumann
solution, and the local coordinate heat equation they imply. -/

noncomputable section
set_option autoImplicit false
open Set Filter Laplacian
open scoped Topology ContDiff

namespace HotSpots.ClassicalPDE
variable {d : ℕ}

structure SmoothNeumannOn (q : Space d → ℝ) (c : ℝ) (U : Space d → ℝ)
    (F : ℝ × Space d → ℝ) (M : ℝ) (J : Set ℝ) : Prop where
  regular : ∀ t ∈ J, ∀ x, q x ≤ c → ContDiffAt ℝ 4 F (t, x)
  heat : ∀ t ∈ J, ∀ x, q x < c →
    directional timeDirection F (t, x) = (Δ (spatialSlice F t)) x -
      inner ℝ (gradient U x) (gradient (spatialSlice F t) x)
  neumann : ∀ t ∈ J, ∀ x, q x = c →
    inner ℝ (gradient (spatialSlice F t) x) (NormalCoordinates.unitNormal (gradient q x)) = 0
  bound : ∀ t ∈ J, ∀ x, q x ≤ c → |F (t, x)| ≤ M

abbrev PositiveSmoothNeumann (q : Space d → ℝ) (c : ℝ) (U : Space d → ℝ)
    (F : ℝ × Space d → ℝ) (M : ℝ) : Prop := SmoothNeumannOn q c U F M (Ioi 0)

theorem local_heat_eventually {q U : Space d → ℝ} {c M : ℝ} {F : ℝ × Space d → ℝ}
    {O : Set (Space d)} {J : Set ℝ} (hJ : IsOpen J) (hF : SmoothNeumannOn q c U F M J)
    (hq : Continuous q) (hO : IsOpen O) (hU : ContDiffOn ℝ ∞ U O)
    (hDO : {x | q x ≤ c} ⊆ O) {t : ℝ} (ht : t ∈ J) {x : Space d} (hx : q x < c) :
    directional timeDirection F =ᶠ[𝓝 (t, x)] diffusion spaceBasis (potentialDrift U) F := by
  have hopen : IsOpen {p : ℝ × Space d | p.1 ∈ J ∧ q p.2 < c} :=
    (hJ.preimage continuous_fst).inter
      (isOpen_lt (hq.comp continuous_snd) continuous_const)
  filter_upwards [hopen.mem_nhds ⟨ht, hx⟩] with p hp
  have hu : DifferentiableAt ℝ U p.2 :=
    ((hU p.2 (hDO hp.2.le)).contDiffAt (hO.mem_nhds (hDO hp.2.le))).differentiableAt (by simp)
  rw [spatial_diffusion hu ((hF.regular p.1 hp.1 p.2 hp.2.le).of_le (by norm_num))]
  exact hF.heat p.1 hp.1 p.2 hp.2

theorem positive_heat_eventually {q U : Space d → ℝ} {c M : ℝ} {F : ℝ × Space d → ℝ}
    {O : Set (Space d)} (hF : PositiveSmoothNeumann q c U F M)
    (hq : Continuous q) (hO : IsOpen O) (hU : ContDiffOn ℝ ∞ U O)
    (hDO : {x | q x ≤ c} ⊆ O) {t : ℝ} (ht : 0 < t) {x : Space d} (hx : q x < c) :
    directional timeDirection F =ᶠ[𝓝 (t, x)] diffusion spaceBasis (potentialDrift U) F :=
  local_heat_eventually isOpen_Ioi hF hq hO hU hDO ht hx

theorem compact_gradient_bound {U : Space d → ℝ} {K O : Set (Space d)}
    (hK : IsCompact K) (hn : K.Nonempty) (hO : IsOpen O)
    (hU : ContDiffOn ℝ ∞ U O) (hKO : K ⊆ O) :
    ∃ L : ℝ, ∀ x ∈ K, ‖gradient U x‖ ≤ L := by
  have hg : ContinuousOn (fun x => ‖gradient U x‖) K := by
    intro x hx
    have hu : ContDiffAt ℝ ∞ U x := (hU x (hKO hx)).contDiffAt (hO.mem_nhds (hKO hx))
    exact (gradient_contDiffAt hu (m := 1) (by decide)).continuousAt.norm.continuousWithinAt
  obtain ⟨x, hx, hm⟩ := hK.exists_isMaxOn hn hg
  exact ⟨‖gradient U x‖, fun y hy => hm hy⟩

end HotSpots.ClassicalPDE
