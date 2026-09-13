import HotSpots.Foundations.ClassicalH1Gradient
import HotSpots.Foundations.ClosureOrderBounds
import Mathlib.Topology.ContinuousMap.Compact

/-! The canonical continuous-to-L2 inclusion for the closed domain,
with representative, order, and injectivity statements. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal

namespace HotSpots.WeightedSobolev
variable {d : ℕ} {D : Set (Space d)}

def closureExtend (f : C(closure D, ℝ)) (x : Space d) : ℝ := by
  classical
  exact if hx : x ∈ closure D then f ⟨x, hx⟩ else 0

theorem closureExtend_apply (f : C(closure D, ℝ)) {x : Space d} (hx : x ∈ closure D) :
    closureExtend f x = f ⟨x, hx⟩ := by simp [closureExtend, hx]

theorem closureExtend_continuousOn (f : C(closure D, ℝ)) :
    ContinuousOn (closureExtend f) (closure D) := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  have he : (closure D).domRestrict (closureExtend f) = f :=
    funext fun x => closureExtend_apply f x.property
  rw [he]
  exact f.continuous

variable (W : Weight D) (ho : IsOpen D) (hb : Bornology.IsBounded D)
variable [CompactSpace (closure D)] [IsFiniteMeasure (volume.restrict D)]

theorem closureExtend_norm_le (f : C(closure D, ℝ)) (x : Space d) :
    ‖closureExtend f x‖ ≤ ‖f‖ := by
  classical
  by_cases hx : x ∈ closure D
  · rw [closureExtend_apply f hx]
    exact f.norm_coe_le_norm _
  · simp [closureExtend, hx]

def closureInputValue (f : C(closure D, ℝ)) : ScalarL2 W :=
  (W.memLp_iff.mpr (bounded_continuous_memLp ho hb (closureExtend_continuousOn f))).toLp (closureExtend f)

theorem closureInputValue_ae (f : C(closure D, ℝ)) :
    closureInputValue W ho hb f =ᵐ[W.measure] closureExtend f :=
  MemLp.coeFn_toLp _

def closureInput : C(closure D, ℝ) →L[ℝ] ScalarL2 W :=
  ({ toFun := closureInputValue W ho hb
     map_add' := by
       intro f g
       apply Lp.ext
       filter_upwards [closureInputValue_ae W ho hb (f + g),
         closureInputValue_ae W ho hb f, closureInputValue_ae W ho hb g,
         Lp.coeFn_add (closureInputValue W ho hb f) (closureInputValue W ho hb g),
         W.ae_iff.mpr (ae_restrict_mem ho.measurableSet)] with x hfg hf hg hadd hxD
       rw [hfg, hadd, Pi.add_apply, hf, hg, closureExtend_apply _ (subset_closure hxD),
         closureExtend_apply _ (subset_closure hxD), closureExtend_apply _ (subset_closure hxD)]
       rfl
     map_smul' := by
       intro c f
       apply Lp.ext
       filter_upwards [closureInputValue_ae W ho hb (c • f), closureInputValue_ae W ho hb f,
         Lp.coeFn_smul c (closureInputValue W ho hb f),
         W.ae_iff.mpr (ae_restrict_mem ho.measurableSet)] with x hcf hf hsm hxD
       change closureInputValue W ho hb (c • f) x = (c • closureInputValue W ho hb f) x
       rw [hcf, hsm, Pi.smul_apply, hf, closureExtend_apply _ (subset_closure hxD),
         closureExtend_apply _ (subset_closure hxD)]
       rfl } : C(closure D, ℝ) →ₗ[ℝ] ScalarL2 W).mkContinuous
    ((measureUnivNNReal W.measure : ℝ) ^ (2 : ENNReal).toReal⁻¹) (by
      intro f
      change ‖closureInputValue W ho hb f‖ ≤
        ((measureUnivNNReal W.measure : ℝ) ^ (2 : ENNReal).toReal⁻¹) * ‖f‖
      apply Lp.norm_le_of_ae_bound (norm_nonneg f)
      filter_upwards [closureInputValue_ae W ho hb f] with x hx
      rw [hx]
      exact closureExtend_norm_le f x)

theorem closureInput_ae (f : C(closure D, ℝ)) :
    closureInput W ho hb f =ᵐ[W.measure] closureExtend f :=
  closureInputValue_ae W ho hb f

theorem closureInput_injective : Function.Injective (closureInput W ho hb) := by
  intro f g hfg
  have he : EqOn (closureExtend f) (closureExtend g) (closure D) := by
    apply StatementAudit.continuous_representatives_agree ho
      (closureExtend_continuousOn f) (closureExtend_continuousOn g)
    apply W.ae_iff.mp
    exact (closureInput_ae W ho hb f).symm.trans (hfg ▸ closureInput_ae W ho hb g)
  ext x
  simpa only [closureExtend_apply _ x.property] using he x.property

theorem closureInput_order_iff (f g : C(closure D, ℝ)) :
    (∀ᵐ x ∂W.measure, closureInput W ho hb f x ≤ closureInput W ho hb g x) ↔
      ∀ x : closure D, f x ≤ g x := by
  constructor
  · intro h
    have hae : ∀ᵐ x ∂volume.restrict D, closureExtend f x ≤ closureExtend g x := by
      apply W.ae_iff.mp
      filter_upwards [h, closureInput_ae W ho hb f, closureInput_ae W ho hb g] with x hx hf hg
      rwa [← hf, ← hg]
    intro x
    simpa only [closureExtend_apply _ x.property] using
      StatementAudit.closure_le_of_ae ho (closureExtend_continuousOn f) (closureExtend_continuousOn g)
        hae x x.property
  · intro h
    filter_upwards [closureInput_ae W ho hb f, closureInput_ae W ho hb g,
      W.ae_iff.mpr (ae_restrict_mem ho.measurableSet)] with x hf hg hxD
    rw [hf, hg, closureExtend_apply _ (subset_closure hxD), closureExtend_apply _ (subset_closure hxD)]
    exact h ⟨x, subset_closure hxD⟩

theorem closureInput_norm_le (f : C(closure D, ℝ)) :
    ∀ᵐ x ∂W.measure, ‖closureInput W ho hb f x‖ ≤ ‖f‖ := by
  filter_upwards [closureInput_ae W ho hb f] with x hx
  rw [hx]
  exact closureExtend_norm_le f x

theorem closureInput_memLp_top (f : C(closure D, ℝ)) :
    MemLp (closureInput W ho hb f) (⊤ : ENNReal) W.measure :=
  OrderL2.memLp_top_of_ae_norm_bound _ _ (closureInput_norm_le W ho hb f)

def closureOfRepresentative (F : Space d → ℝ) (hF : ContinuousOn F (closure D)) :
    C(closure D, ℝ) :=
  ⟨fun x => F x, continuousOn_iff_continuous_restrict.mp hF⟩

theorem closureOfRepresentative_input {F : Space d → ℝ} (hF : ContinuousOn F (closure D))
    (f : ScalarL2 W) (he : f =ᵐ[W.measure] F) :
    closureInput W ho hb (closureOfRepresentative F hF) = f := by
  apply Lp.ext
  filter_upwards [closureInput_ae W ho hb (closureOfRepresentative F hF), he,
    W.ae_iff.mpr (ae_restrict_mem ho.measurableSet)] with x hx hy hxD
  rw [hx, closureExtend_apply _ (subset_closure hxD), hy]
  rfl


theorem closureInput_norm_iff (f : C(closure D, ℝ)) {M : ℝ} (hM : 0 ≤ M) :
    (∀ᵐ x ∂W.measure, ‖closureInput W ho hb f x‖ ≤ M) ↔ ‖f‖ ≤ M := by
  constructor
  · intro h
    apply (ContinuousMap.norm_le f hM).mpr
    have hae : ∀ᵐ x ∂volume.restrict D, ‖closureExtend f x‖ ≤ M := by
      apply W.ae_iff.mp
      filter_upwards [h, closureInput_ae W ho hb f] with x hx he
      rwa [← he]
    intro x
    simpa only [closureExtend_apply _ x.property] using
      StatementAudit.closure_norm_le_of_ae ho (closureExtend_continuousOn f) hae x x.property
  · intro h
    exact (closureInput_norm_le W ho hb f).mono fun _ hx => hx.trans h

theorem closureInput_const (c : ℝ) :
    closureInput W ho hb (ContinuousMap.const (closure D) c) = c • FiniteMean.oneL2 W.measure := by
  apply Lp.ext
  filter_upwards [closureInput_ae W ho hb (ContinuousMap.const (closure D) c),
    OrderL2.smul_one_ae W.measure c, W.ae_iff.mpr (ae_restrict_mem ho.measurableSet)] with x hx hy hxD
  rw [hx, hy, closureExtend_apply _ (subset_closure hxD)]
  rfl

end HotSpots.WeightedSobolev
