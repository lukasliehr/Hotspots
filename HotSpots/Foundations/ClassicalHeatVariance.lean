import HotSpots.Foundations.BernsteinAuxiliary
import HotSpots.Foundations.ConvexParabolicComparison

/-! The sharp variance barrier on a positive time strip. Its residual is
exactly twice the squared gradient minus the prescribed Lipschitz bound. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open Set Filter Laplacian
open scoped Topology ContDiff

namespace HotSpots.ClassicalPDE
variable {d : ℕ}

theorem cylinderRegularity_of_contDiffAt {F : ℝ × Space d → ℝ}
    {s t : ℝ} {K : Set (Space d)}
    (hF : ∀ τ ∈ Icc s t, ∀ x ∈ K, ContDiffAt ℝ 2 F (τ, x)) :
    CylinderRegularity (fun τ x => F (τ, x))
      (fun τ x => directional timeDirection F (τ, x)) s t K := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    exact (hF p.1 hp.1 p.2 hp.2).continuousAt.continuousWithinAt
  · intro τ hτ x hx
    exact spatialSlice_contDiffAt (hF τ hτ x hx)
  · intro τ hτ x hx
    exact (time_hasDerivAt ((hF τ hτ x hx).differentiableAt (by norm_num))).hasDerivWithinAt

def varianceBarrier (F G : ℝ × Space d → ℝ) (L : ℝ) (p : ℝ × Space d) : ℝ :=
  (G p + (-1 : ℝ) • (F p ^ 2)) + (-2 * L ^ 2) • timeWeight 0 p

theorem varianceBarrier_contDiffAt {F G : ℝ × Space d → ℝ} {p : ℝ × Space d}
    (hF : ContDiffAt ℝ 2 F p) (hG : ContDiffAt ℝ 2 G p) (L : ℝ) :
    ContDiffAt ℝ 2 (varianceBarrier F G L) p :=
  (hG.add ((hF.pow 2).const_smul (-1 : ℝ))).add
    (((timeWeight_contDiff 0).contDiffAt.of_le (by decide)).const_smul (-2 * L ^ 2))

theorem varianceBarrier_residual {F G : ℝ × Space d → ℝ} {p : ℝ × Space d}
    (hF : ContDiffAt ℝ 2 F p) (hG : ContDiffAt ℝ 2 G p)
    (b : Fin d → ℝ × Space d → ℝ) (L : ℝ)
    (hf : directional timeDirection F p = diffusion spaceBasis b F p)
    (hg : directional timeDirection G p = diffusion spaceBasis b G p) :
    residual spaceBasis b timeDirection (varianceBarrier F G L) p =
      2 * ∑ i, directional (spaceBasis i) F p ^ 2 - 2 * L ^ 2 := by
  have hQ := hF.pow 2
  have hT : ContDiffAt ℝ 2 (timeWeight (d := d) 0) p :=
    (timeWeight_contDiff 0).contDiffAt.of_le (by decide)
  change residual spaceBasis b timeDirection
    (fun y => (G y + (-1 : ℝ) • (F y ^ 2)) + (-2 * L ^ 2) • timeWeight 0 y) p = _
  rw [residual_add _ _ _ (hG.add (hQ.const_smul (-1 : ℝ)))
    (hT.const_smul (-2 * L ^ 2)), residual_add _ _ _ hG (hQ.const_smul (-1 : ℝ)),
    residual_const_smul _ _ _ hQ, residual_const_smul _ _ _ hT,
    heat_square_residual _ _ _ hF hf, timeWeight_residual]
  have hgz : residual spaceBasis b timeDirection G p = 0 := by
    rw [residual, hg, sub_self]
  rw [hgz]
  unfold coordinateEnergy
  ring

theorem varianceBarrier_normal {F G : ℝ × Space d → ℝ} {t : ℝ} {x : Space d}
    (hF : ContDiffAt ℝ 2 F (t, x)) (hG : ContDiffAt ℝ 2 G (t, x))
    (v : Space d) (L : ℝ)
    (hf : inner ℝ (gradient (spatialSlice F t) x) v = 0)
    (hg : inner ℝ (gradient (spatialSlice G t) x) v = 0) :
    inner ℝ (gradient (spatialSlice (varianceBarrier F G L) t) x) v = 0 := by
  have hfs := (spatialSlice_contDiffAt hF).differentiableAt (by norm_num)
  have hgs := (spatialSlice_contDiffAt hG).differentiableAt (by norm_num)
  rw [inner_gradient_left]
  change directional v (fun y =>
    (spatialSlice G t y + (-1 : ℝ) • (spatialSlice F t y ^ 2)) + (-2 * L ^ 2) * (t - 0)) x = 0
  have hA : DifferentiableAt ℝ (fun y => spatialSlice G t y + (-1 : ℝ) • (spatialSlice F t y ^ 2)) x :=
    hgs.add ((hfs.pow 2).const_smul (-1 : ℝ))
  rw [directional_add (f := fun y => spatialSlice G t y + (-1 : ℝ) • (spatialSlice F t y ^ 2))
    (g := fun _ => (-2 * L ^ 2) * (t - 0)) hA (differentiableAt_const _),
    directional_add (f := spatialSlice G t) (g := fun y => (-1 : ℝ) • (spatialSlice F t y ^ 2))
      hgs ((hfs.pow 2).const_smul (-1 : ℝ)),
    directional_const_smul (f := fun y => spatialSlice F t y ^ 2) (hfs.pow 2), directional_square hfs]
  have hf' : directional v (spatialSlice F t) x = 0 := by
    rw [directional, ← inner_gradient_left]; exact hf
  have hg' : directional v (spatialSlice G t) x = 0 := by
    rw [directional, ← inner_gradient_left]; exact hg
  change (fderiv ℝ (spatialSlice F t) x) v = 0 at hf'
  change (fderiv ℝ (spatialSlice G t) x) v = 0 at hg'
  simp [hf', hg', directional]

theorem classical_heat_variance_comparison {q U : Space d → ℝ} {c s t B L K : ℝ}
    {F G : ℝ × Space d → ℝ}
    (hq : ContDiff ℝ ∞ q) (hqc : ConvexOn ℝ univ q)
    (hb : Bornology.IsBounded {x | q x < c})
    (hn : ({x | q x < c} : Set (Space d)).Nonempty)
    (hg : ∀ x ∈ frontier {x | q x < c}, gradient q x ≠ 0)
    (hU : Differentiable ℝ U)
    (hK : ∀ x ∈ closure {x | q x < c}, ‖gradient U x‖ ≤ K)
    (hL : 0 ≤ L)
    (hF : ∀ τ ∈ Icc s t, ∀ x ∈ closure {x | q x < c}, ContDiffAt ℝ 2 F (τ, x))
    (hG : ∀ τ ∈ Icc s t, ∀ x ∈ closure {x | q x < c}, ContDiffAt ℝ 2 G (τ, x))
    (hf : ∀ τ ∈ Ioc s t, ∀ x, q x < c →
      directional timeDirection F (τ, x) = (Δ (spatialSlice F τ)) x -
        inner ℝ (gradient U x) (gradient (spatialSlice F τ) x))
    (hh : ∀ τ ∈ Ioc s t, ∀ x, q x < c →
      directional timeDirection G (τ, x) = (Δ (spatialSlice G τ)) x -
        inner ℝ (gradient U x) (gradient (spatialSlice G τ) x))
    (hgrad : ∀ τ ∈ Ioc s t, ∀ x, q x < c → ‖gradient (spatialSlice F τ) x‖ ≤ L)
    (hfn : ∀ τ ∈ Icc s t, ∀ x ∈ frontier {x | q x < c},
      inner ℝ (gradient (spatialSlice F τ) x) (NormalCoordinates.unitNormal (gradient q x)) = 0)
    (hgn : ∀ τ ∈ Icc s t, ∀ x ∈ frontier {x | q x < c},
      inner ℝ (gradient (spatialSlice G τ) x) (NormalCoordinates.unitNormal (gradient q x)) = 0)
    (hstart : ∀ x ∈ closure {x | q x < c}, G (s, x) - F (s, x) ^ 2 - 2 * L ^ 2 * s ≤ B) :
    ∀ τ ∈ Icc s t, ∀ x ∈ closure {x | q x < c},
      G (τ, x) - F (τ, x) ^ 2 - 2 * L ^ 2 * τ ≤ B := by
  have hreg := fun τ hτ x hx => varianceBarrier_contDiffAt (hF τ hτ x hx) (hG τ hτ x hx) L
  have hcomp := convex_parabolic_comparison (B := B) hq hqc hb hn hg hK
    (cylinderRegularity_of_contDiffAt hreg)
  have hr : ∀ τ ∈ Ioc s t, ∀ x, q x < c →
      directional timeDirection (varianceBarrier F G L) (τ, x) -
        (Δ (spatialSlice (varianceBarrier F G L) τ)) x +
        inner ℝ (gradient U x) (gradient (spatialSlice (varianceBarrier F G L) τ) x) ≤ 0 := by
    intro τ hτ x hx
    have hxcl : x ∈ closure {y | q y < c} := subset_closure hx
    have ht : τ ∈ Icc s t := ⟨hτ.1.le, hτ.2⟩
    have hFr := hF τ ht x hxcl
    have hGr := hG τ ht x hxcl
    have he := varianceBarrier_residual hFr hGr (potentialDrift U) L
      (by rw [spatial_diffusion (hU x) hFr]; exact hf τ hτ x hx)
      (by rw [spatial_diffusion (hU x) hGr]; exact hh τ hτ x hx)
    rw [residual, spatial_diffusion (hU x) (hreg τ ht x hxcl),
      ← spatialSlice_gradient_square (hFr.differentiableAt (by norm_num))] at he
    have hbnd := hgrad τ hτ x hx
    nlinarith [(sq_le_sq₀ (norm_nonneg _) hL).mpr hbnd]
  have hnrm : ∀ τ ∈ Icc s t, ∀ x ∈ frontier {y | q y < c},
      inner ℝ (gradient (spatialSlice (varianceBarrier F G L) τ) x)
        (NormalCoordinates.unitNormal (gradient q x)) ≤ 0 := by
    intro τ hτ x hx
    exact le_of_eq (varianceBarrier_normal (hF τ hτ x (frontier_subset_closure hx))
      (hG τ hτ x (frontier_subset_closure hx)) _ L (hfn τ hτ x hx) (hgn τ hτ x hx))
  have hs : ∀ x ∈ closure {y | q y < c}, varianceBarrier F G L (s, x) ≤ B := by
    intro x hx
    convert hstart x hx using 1 <;> simp [varianceBarrier, timeWeight, smul_eq_mul] <;> ring
  have hall := hcomp hr hnrm hs
  intro τ hτ x hx
  convert hall τ hτ x hx using 1 <;> simp [varianceBarrier, timeWeight, smul_eq_mul] <;> ring

end HotSpots.ClassicalPDE
