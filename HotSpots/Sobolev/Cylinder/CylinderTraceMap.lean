import HotSpots.Sobolev.Cylinder.CylinderTraceLinearity
import HotSpots.Sobolev.Cylinder.CylinderTraceBound

/-! Constructed bounded linear endpoint maps on the actual cylinder graph. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.Cylinder

variable {n : ℕ} {A : ℝ} {B : Set (Space n)} (hA : 0 < A) (ho : IsOpen B)
  (hb : Bornology.IsBounded B) (hc : Convex ℝ B) (hn : B.Nonempty) (right : Bool)

def traceL2 (u : Sobolev.graph (domain A B)) : Lp ℝ 2 (volume.restrict B) :=
  (traceValue_memLp hA ho hb hc hn right (Sobolev.hasH1Gradient u)).toLp
    (traceValue A right (Sobolev.scalarMap (domain A B) u) (Sobolev.gradientMap (domain A B) u))

theorem traceL2_ae (u : Sobolev.graph (domain A B)) :
    traceL2 hA ho hb hc hn right u =ᵐ[volume.restrict B]
      traceValue A right (Sobolev.scalarMap (domain A B) u) (Sobolev.gradientMap (domain A B) u) :=
  (traceValue_memLp hA ho hb hc hn right (Sobolev.hasH1Gradient u)).coeFn_toLp

theorem traceL2_add (u v : Sobolev.graph (domain A B)) :
    traceL2 hA ho hb hc hn right (u + v) = traceL2 hA ho hb hc hn right u + traceL2 hA ho hb hc hn right v := by
  have hs : Sobolev.scalarMap (domain A B) (u + v) =ᵐ[volume.restrict (domain A B)]
      (⇑(Sobolev.scalarMap (domain A B) u) + ⇑(Sobolev.scalarMap (domain A B) v)) := by
    rw [map_add]
    exact Lp.coeFn_add _ _
  have he := traceValue_congr_ae hA ho hb hc hn right (Sobolev.hasH1Gradient (u + v))
    ((Sobolev.hasH1Gradient u).add (Sobolev.hasH1Gradient v)) hs
  have ha := traceValue_add hA ho hb hc hn right (Sobolev.hasH1Gradient u) (Sobolev.hasH1Gradient v)
  apply Lp.ext
  exact (traceL2_ae hA ho hb hc hn right (u + v)).trans (he.trans (ha.trans
    (((traceL2_ae hA ho hb hc hn right u).add (traceL2_ae hA ho hb hc hn right v)).symm.trans
      (Lp.coeFn_add _ _).symm)))

theorem traceL2_smul (c : ℝ) (u : Sobolev.graph (domain A B)) :
    traceL2 hA ho hb hc hn right (c • u) = c • traceL2 hA ho hb hc hn right u := by
  have hs : Sobolev.scalarMap (domain A B) (c • u) =ᵐ[volume.restrict (domain A B)]
      c • ⇑(Sobolev.scalarMap (domain A B) u) := by
    rw [map_smul]
    exact Lp.coeFn_smul _ _
  have he := traceValue_congr_ae hA ho hb hc hn right (Sobolev.hasH1Gradient (c • u))
    ((Sobolev.hasH1Gradient u).smul c) hs
  have hm := traceValue_smul hA ho hb hc hn right (Sobolev.hasH1Gradient u) c
  have hmout : (fun y => c * traceL2 hA ho hb hc hn right u y) =ᵐ[volume.restrict B]
      (fun y => c * traceValue A right (Sobolev.scalarMap (domain A B) u)
        (Sobolev.gradientMap (domain A B) u) y) :=
    (traceL2_ae hA ho hb hc hn right u).mono fun _ hy => congrArg (fun x => c * x) hy
  apply Lp.ext
  exact (traceL2_ae hA ho hb hc hn right (c • u)).trans
    (he.trans (hm.trans (hmout.symm.trans (Lp.coeFn_smul c (traceL2 hA ho hb hc hn right u)).symm)))

theorem traceL2_norm_sq_le (u : Sobolev.graph (domain A B)) :
    ‖traceL2 hA ho hb hc hn right u‖ ^ 2 ≤
      (2 / A) * (∫ z in domain A B, ‖Sobolev.scalarMap (domain A B) u z‖ ^ 2) +
      (2 * A) * (∫ z in domain A B, ‖axial n (Sobolev.gradientMap (domain A B) u z)‖ ^ 2) := by
  unfold traceL2
  rw [Sobolev.norm_toLp_sq]
  exact integral_traceValue_sq_le hA ho hb hc hn right (Sobolev.hasH1Gradient u)

theorem traceL2_norm_le (u : Sobolev.graph (domain A B)) :
    ‖traceL2 hA ho hb hc hn right u‖ ≤ Real.sqrt (2 / A + 2 * A) * ‖u‖ := by
  have hs : (∫ z in domain A B, ‖Sobolev.scalarMap (domain A B) u z‖ ^ 2) ≤ ‖u‖ ^ 2 := by
    rw [← BoundedWeight.l2_norm_sq_integral]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (Sobolev.norm_scalarMap_le u)
  have hg : (∫ z in domain A B, ‖axial n (Sobolev.gradientMap (domain A B) u z)‖ ^ 2) ≤ ‖u‖ ^ 2 := by
    have hi := integral_mono ((axial n).comp_memLp' (Lp.memLp (Sobolev.gradientMap (domain A B) u))).norm.integrable_sq
      (Lp.memLp (Sobolev.gradientMap (domain A B) u)).norm.integrable_sq
      (fun z => (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
        (axial_norm_le n (Sobolev.gradientMap (domain A B) u z)))
    apply hi.trans
    rw [← BoundedWeight.l2_norm_sq_integral]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (Sobolev.norm_gradientMap_le u)
  have ht := (traceL2_norm_sq_le hA ho hb hc hn right u).trans
    (add_le_add (mul_le_mul_of_nonneg_left hs (by positivity))
      (mul_le_mul_of_nonneg_left hg (by positivity)))
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ Real.sqrt (2 / A + 2 * A) * ‖u‖)).mp
  rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 / A + 2 * A), add_mul]
  exact ht

def trace : Sobolev.graph (domain A B) →L[ℝ] Lp ℝ 2 (volume.restrict B) :=
  LinearMap.mkContinuous
    { toFun := traceL2 hA ho hb hc hn right
      map_add' := traceL2_add hA ho hb hc hn right
      map_smul' := fun c u => by simpa using traceL2_smul hA ho hb hc hn right c u }
    (Real.sqrt (2 / A + 2 * A)) (traceL2_norm_le hA ho hb hc hn right)

theorem trace_ae (u : Sobolev.graph (domain A B)) :
    trace hA ho hb hc hn right u =ᵐ[volume.restrict B]
      traceValue A right (Sobolev.scalarMap (domain A B) u) (Sobolev.gradientMap (domain A B) u) :=
  traceL2_ae hA ho hb hc hn right u

end HotSpots.Cylinder
