import HotSpots.Heat.Approximation.WeightedDualTest
import HotSpots.Heat.Approximation.WeightedAmbientScale
import HotSpots.Heat.Approximation.L2RestrictedMeasure
import HotSpots.Sobolev.Cylinder.WeightedDomainRestriction
import HotSpots.Sobolev.WeakGradient.TestFunctionals

/-! Compact interior tests pass to a weak limit of separate scalar and
gradient zero extensions, using the inverse density in the dual tests. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology

namespace HotSpots.InnerDomain
open WeightedSobolev

variable {d : ℕ} {D U : Set (Space d)} (W : Weight D) (V : Weight U)
  (hU : MeasurableSet U) (hmeasure : V.measure = W.measure.restrict U)

def zeroAmbient (u : Ambient V) : Ambient W :=
  WithLp.toLp 2 (L2Restriction.extend hU hmeasure u.fst, L2Restriction.extend hU hmeasure u.snd)

theorem zeroAmbient_fst_norm (u : Ambient V) : ‖(zeroAmbient W V hU hmeasure u).fst‖ = ‖u.fst‖ :=
  L2Restriction.extend_norm hU hmeasure u.fst

theorem zeroAmbient_snd_norm (u : Ambient V) : ‖(zeroAmbient W V hU hmeasure u).snd‖ = ‖u.snd‖ :=
  L2Restriction.extend_norm hU hmeasure u.snd

def dualTest (φ : Sobolev.Test D) (v : Space d) : Ambient W :=
  WithLp.toLp 2 (W.inverseTest (φ.scalar v), W.inverseTest (φ.vector v))

theorem dualTest_pairing (φ : Sobolev.Test D) (v : Space d) (z : Ambient W) :
    inner ℝ z (dualTest W φ v) = φ.functional v ((ambientEquiv W).symm z) := by
  change inner ℝ z.fst (W.inverseTest (φ.scalar v)) +
    inner ℝ z.snd (W.inverseTest (φ.vector v)) = _
  rw [W.inner_inverseTest, W.inner_inverseTest]
  change inner ℝ (W.toBase ℝ z.fst) (φ.scalar v) +
    inner ℝ (W.toBase (Space d) z.snd) (φ.vector v) =
      inner ℝ (φ.scalar v) (W.toBase ℝ z.fst) +
        inner ℝ (φ.vector v) (W.toBase (Space d) z.snd)
  rw [real_inner_comm (W.toBase ℝ z.fst), real_inner_comm (W.toBase (Space d) z.snd)]

theorem zeroAmbient_test (hUD : U ⊆ D) (u : graph V) (φ : Sobolev.Test D)
    (hs : tsupport φ ⊆ U) (v : Space d) :
    φ.functional v ((ambientEquiv W).symm (zeroAmbient W V hU hmeasure u.val)) = 0 := by
  rw [Sobolev.Test.functional_apply]
  have hfa : ((ambientEquiv W).symm (zeroAmbient W V hU hmeasure u.val)).fst
      =ᵐ[volume.restrict D] U.indicator (scalarMap V u) :=
    (W.toBase_ae ℝ _).trans (W.base_absolutelyContinuous.ae_eq (L2Restriction.extend_ae hU hmeasure _))
  have hGa : ((ambientEquiv W).symm (zeroAmbient W V hU hmeasure u.val)).snd
      =ᵐ[volume.restrict D] U.indicator (gradientMap V u) :=
    (W.toBase_ae (Space d) _).trans (W.base_absolutelyContinuous.ae_eq (L2Restriction.extend_ae hU hmeasure _))
  have hf : (∫ x in D, ((ambientEquiv W).symm (zeroAmbient W V hU hmeasure u.val)).fst x *
      (fderiv ℝ φ x) v) = ∫ x in U, scalarMap V u x * (fderiv ℝ φ x) v := by
    calc
      _ = ∫ x in D, U.indicator (fun y => scalarMap V u y * (fderiv ℝ φ y) v) x := by
        apply integral_congr_ae
        filter_upwards [hfa] with x hx
        rw [hx]
        by_cases hm : x ∈ U <;> simp [hm]
      _ = _ := by rw [integral_indicator hU, Measure.restrict_restrict_of_subset hUD]
  have hG : (∫ x in D, inner ℝ
      (((ambientEquiv W).symm (zeroAmbient W V hU hmeasure u.val)).snd x) v * φ x) =
      ∫ x in U, inner ℝ (gradientMap V u x) v * φ x := by
    calc
      _ = ∫ x in D, U.indicator (fun y => inner ℝ (gradientMap V u y) v * φ y) x := by
        apply integral_congr_ae
        filter_upwards [hGa] with x hx
        rw [hx]
        by_cases hm : x ∈ U <;> simp [hm]
      _ = _ := by rw [integral_indicator hU, Measure.restrict_restrict_of_subset hUD]
  rw [hf, hG, (hasH1Gradient V u).2.2 φ φ.smooth φ.compact hs v, neg_add_cancel]

theorem weak_limit_mem_graph {z : ℕ → Ambient W} {u : Ambient W}
    (h : HilbertWeak.WeakConverges z u)
    (htest : ∀ (φ : Sobolev.Test D) (v : Space d),
      ∀ᶠ j in atTop, φ.functional v ((ambientEquiv W).symm (z j)) = 0) : u ∈ graph W := by
  have hzero (φ : Sobolev.Test D) (v : Space d) :
      φ.functional v ((ambientEquiv W).symm u) = 0 := by
    have ht := h (dualTest W φ v)
    simp only [dualTest_pairing] at ht
    exact tendsto_nhds_unique ht
      (tendsto_const_nhds.congr' ((htest φ v).mono fun _ hj => hj.symm))
  have hbase : HasH1Gradient D ((ambientEquiv W).symm u).fst ((ambientEquiv W).symm u).snd := by
    refine ⟨Lp.memLp _, Lp.memLp _, ?_⟩
    intro φ hφ hc hs v
    have hz := hzero ⟨φ, hφ, hc, hs⟩ v
    rw [Sobolev.Test.functional_apply] at hz
    exact add_eq_zero_iff_eq_neg.mp hz
  apply (mem_graph_iff W u).mpr
  exact hbase.congr (W.toBase_ae ℝ u.fst) (W.toBase_ae (Space d) u.snd)

theorem inner_zero_graph_limit {A : ℕ → Set (Space d)} (Vj : ∀ j, Weight (A j))
    (hA : ∀ j, MeasurableSet (A j)) (hAD : ∀ j, A j ⊆ D)
    (hμ : ∀ j, (Vj j).measure = W.measure.restrict (A j))
    (hinner : ∀ S : Set (Space d), IsCompact S → S ⊆ D → ∀ᶠ j in atTop, S ⊆ A j)
    (F : ∀ j, graph (Vj j)) {u : Ambient W}
    (h : HilbertWeak.WeakConverges (fun j => zeroAmbient W (Vj j) (hA j) (hμ j) (F j).val) u) :
    u ∈ graph W := by
  apply weak_limit_mem_graph W h
  intro φ v
  filter_upwards [hinner (tsupport φ) φ.compact φ.supported] with j hj
  exact zeroAmbient_test W (Vj j) (hA j) (hμ j) (hAD j) (F j) φ hj v

end HotSpots.InnerDomain
