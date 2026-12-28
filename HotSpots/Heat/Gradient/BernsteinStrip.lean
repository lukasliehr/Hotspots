import HotSpots.Heat.Gradient.SmoothNeumannData

/-! Applying the proved comparison principle to the Bernstein auxiliary
function on every strictly positive closed time strip. -/

noncomputable section
set_option autoImplicit false
open Set Filter Laplacian
open scoped Topology ContDiff

namespace HotSpots.ClassicalPDE
variable {d : ℕ} {q U : Space d → ℝ} {c M : ℝ} {F : ℝ × Space d → ℝ}
  {O : Set (Space d)}

theorem bernstein_strip_bound_on (hq : ContDiff ℝ ∞ q) (hc : ConvexOn ℝ univ q)
    (hb : Bornology.IsBounded {x | q x < c}) (hn : ({x | q x < c} : Set (Space d)).Nonempty)
    (hg : ∀ x, q x = c → gradient q x ≠ 0)
    (hO : IsOpen O) (hU : ContDiffOn ℝ ∞ U O) (hUc : ConvexOn ℝ O U)
    (hDO : {x | q x ≤ c} ⊆ O) {J : Set ℝ} (hJ : IsOpen J) (hF : SmoothNeumannOn q c U F M J)
    {s t : ℝ} (hIJ : Icc s t ⊆ J) (hst : s ≤ t) {x : Space d} (hx : q x ≤ c) :
    (t - s) * ‖gradient (spatialSlice F t) x‖ ^ 2 ≤ M ^ 2 / 2 := by
  have hopen : IsOpen {x | q x < c} := isOpen_lt hq.continuous continuous_const
  obtain ⟨a, ha, r, R, hr, _, hi, ho⟩ := ConvexDomain.exists_inner_outer_balls hopen hb hn
  have hcl := ConvexExhaustion.sublevel_closure_of_point hq.continuous hc ha
  have hcompact : IsCompact {x | q x ≤ c} := hcl ▸ hb.isCompact_closure
  obtain ⟨K, hK⟩ := compact_gradient_bound hcompact ⟨a, (show q a < c from ha).le⟩ hO hU hDO
  have hu (y : Space d) (hy : q y ≤ c) : ContDiffAt ℝ 2 U y :=
    ((hU y (hDO hy)).contDiffAt (hO.mem_nhds (hDO hy))).of_le (by decide)
  let H : ℝ → Space d → ℝ := spatialSlice (bernsteinAux F s)
  let Ht : ℝ → Space d → ℝ := fun τ y => directional timeDirection (bernsteinAux F s) (τ, y)
  have hB (τ : ℝ) (hτ : τ ∈ Icc s t) (y : Space d) (hy : q y ≤ c) :
      ContDiffAt ℝ 2 (bernsteinAux F s) (τ, y) :=
    bernsteinAux_contDiffAt (hF.regular τ (hIJ hτ) y hy) s
  have hH : CylinderRegularity H Ht s t {x | q x ≤ c} := by
    constructor
    · intro p hp
      exact (hB p.1 hp.1 p.2 hp.2).continuousAt.continuousWithinAt
    · intro τ hτ y hy
      exact spatialSlice_contDiffAt (hB τ hτ y hy)
    · intro τ hτ y hy
      exact (time_hasDerivAt ((hB τ hτ y hy).differentiableAt (by norm_num))).hasDerivWithinAt
  have hcomp : ∀ τ ∈ Icc s t, ∀ y, q y ≤ c → H τ y ≤ M ^ 2 / 2 := by
    refine comparison_with_inner_ball (R := R) (b := gradient U) hq hc hcompact hg hr hi ?_ hK hH ?_ ?_ ?_
    · intro y hy
      have hym : y ∈ closure {x | q x < c} := by rw [hcl]; exact hy
      simpa only [Metric.mem_closedBall, dist_eq_norm] using ho hym
    · intro τ hτ y hy
      have hτmem := hIJ (show τ ∈ Icc s t from ⟨hτ.1.le, hτ.2⟩)
      have heq := local_heat_eventually hJ hF hq.continuous hO hU hDO hτmem hy
      have hres := bernsteinAux_residual_nonpos (hF.regular τ hτmem y hy.le) (hu y hy.le)
        hUc (hO.mem_nhds (hDO hy.le)) hτ.1.le heq
      rw [residual, spatial_diffusion ((hu y hy.le).differentiableAt (by norm_num))
        (hB τ ⟨hτ.1.le, hτ.2⟩ y hy.le)] at hres
      change directional timeDirection (bernsteinAux F s) (τ, y) -
        (Δ (spatialSlice (bernsteinAux F s) τ)) y +
        inner ℝ (gradient U y) (gradient (spatialSlice (bernsteinAux F s) τ) y) ≤ 0
      linarith
    · intro τ hτ y hy
      exact bernsteinAux_normal_nonpos hq hc hy (hg y hy)
        (hF.regular τ (hIJ hτ) y hy.le) hτ.1
        (hF.neumann τ (hIJ hτ))
    · intro y hy
      change bernsteinAux F s (s, y) ≤ M ^ 2 / 2
      rw [bernsteinAux_start]
      have hbound := hF.bound s (hIJ ⟨le_rfl, hst⟩) y hy
      have hM : 0 ≤ M := (abs_nonneg _).trans hbound
      have hsquare := (sq_le_sq₀ (abs_nonneg (F (s, y))) hM).mpr hbound
      rw [sq_abs] at hsquare
      linarith
  have hend := hcomp t ⟨hst, le_rfl⟩ x hx
  change bernsteinAux F s (t, x) ≤ M ^ 2 / 2 at hend
  rw [bernsteinAux_value ((hF.regular t (hIJ ⟨hst, le_rfl⟩) x hx).differentiableAt (by norm_num)) s] at hend
  nlinarith [sq_nonneg (F (t, x))]

theorem bernstein_strip_bound (hq : ContDiff ℝ ∞ q) (hc : ConvexOn ℝ univ q)
    (hb : Bornology.IsBounded {x | q x < c}) (hn : ({x | q x < c} : Set (Space d)).Nonempty)
    (hg : ∀ x, q x = c → gradient q x ≠ 0)
    (hO : IsOpen O) (hU : ContDiffOn ℝ ∞ U O) (hUc : ConvexOn ℝ O U)
    (hDO : {x | q x ≤ c} ⊆ O) (hF : PositiveSmoothNeumann q c U F M)
    {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) {x : Space d} (hx : q x ≤ c) :
    (t - s) * ‖gradient (spatialSlice F t) x‖ ^ 2 ≤ M ^ 2 / 2 :=
  bernstein_strip_bound_on hq hc hb hn hg hO hU hUc hDO isOpen_Ioi hF
    (fun _ hτ => hs.trans_le hτ.1) hst hx

end HotSpots.ClassicalPDE
