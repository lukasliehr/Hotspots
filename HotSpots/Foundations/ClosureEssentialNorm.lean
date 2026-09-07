import HotSpots.Foundations.Basic
import HotSpots.Foundations.HeatTwoInfinity

/-! A continuous representative on the closure realizes its essential norm. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal

namespace HotSpots.StatementAudit

theorem closure_norm_le_of_ae {d : ℕ} {K : Set (Space d)} {u : Space d → ℝ} {C : ℝ}
    (ho : IsOpen K) (hu : ContinuousOn u (closure K))
    (h : ∀ᵐ x ∂volume.restrict K, ‖u x‖ ≤ C) : ∀ x ∈ closure K, ‖u x‖ ≤ C := by
  have he : EqOn (fun x => ‖u x‖) (fun x => min (‖u x‖) C) (closure K) := by
    apply continuous_representatives_agree ho hu.norm (hu.norm.inf' continuousOn_const)
    filter_upwards [h] with x hx
    exact (min_eq_left hx).symm
  intro x hx
  exact (he hx).trans_le (min_le_right _ _)

theorem closure_max_norm_le_of_ae {d : ℕ} {K : Set (Space d)} {u : Space d → ℝ} {C : ℝ}
    (ho : IsOpen K) (hb : Bornology.IsBounded K) (hn : K.Nonempty)
    (hu : ContinuousOn u (closure K)) (h : ∀ᵐ x ∂volume.restrict K, ‖u x‖ ≤ C) :
    maxOn (closure K) (fun x => ‖u x‖) ≤ C := by
  obtain ⟨x, hx, he⟩ := maxOn_attained hb.isCompact_closure (hn.mono subset_closure) hu.norm
  rw [← he]
  exact closure_norm_le_of_ae ho hu h x hx

end HotSpots.StatementAudit

namespace HotSpots.OrderL2

theorem ae_norm_le_essential {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f : Lp ℝ 2 μ) (hf : MemLp f (⊤ : ENNReal) μ) :
    ∀ᵐ x ∂μ, ‖f x‖ ≤ (eLpNorm f (⊤ : ENNReal) μ).toReal := by
  have h : ∀ᵐ x ∂μ, ‖f x‖ₑ ≤ eLpNorm f (⊤ : ENNReal) μ := by
    simpa only [eLpNorm_exponent_top] using (ae_le_eLpNormEssSup (f := f) (μ := μ))
  filter_upwards [h] with x hx
  simpa only [toReal_enorm] using ENNReal.toReal_mono hf.2.ne hx

end HotSpots.OrderL2

namespace HotSpots.WeightedSobolev

theorem continuous_closure_max_le {d : ℕ} {K : Set (Space d)} (W : Weight K)
    (ho : IsOpen K) (hb : Bornology.IsBounded K) (hn : K.Nonempty)
    (f : ScalarL2 W) {u : Space d → ℝ} {C : ℝ} (hu : ContinuousOn u (closure K))
    (hrep : f =ᵐ[W.measure] u) (hbound : ∀ᵐ x ∂W.measure, ‖f x‖ ≤ C) :
    maxOn (closure K) (fun x => ‖u x‖) ≤ C := by
  apply StatementAudit.closure_max_norm_le_of_ae ho hb hn hu
  apply W.ae_iff.mp
  filter_upwards [hrep, hbound] with x hx hbx
  rwa [← hx]

theorem continuous_closure_essential_norm {d : ℕ} {K : Set (Space d)} (W : Weight K)
    (ho : IsOpen K) (hb : Bornology.IsBounded K) (hn : K.Nonempty)
    (f : ScalarL2 W) {u : Space d → ℝ} (hu : ContinuousOn u (closure K))
    (hrep : f =ᵐ[W.measure] u) :
    MemLp f (⊤ : ENNReal) W.measure ∧
      maxOn (closure K) (fun x => ‖u x‖) = (eLpNorm f (⊤ : ENNReal) W.measure).toReal := by
  have hcompact := hb.isCompact_closure
  have hnonempty := hn.mono subset_closure
  obtain ⟨x, hx, he⟩ := StatementAudit.maxOn_attained hcompact hnonempty hu.norm
  have hmax := (StatementAudit.maxOn_isLUB hcompact hnonempty hu.norm).1
  have hM : 0 ≤ maxOn (closure K) (fun x => ‖u x‖) := he ▸ norm_nonneg (u x)
  have hbound : ∀ᵐ y ∂W.measure, ‖f y‖ ≤ maxOn (closure K) (fun x => ‖u x‖) := by
    filter_upwards [hrep, W.ae_iff.mpr (ae_restrict_mem ho.measurableSet)] with y hy hyK
    rw [hy]
    exact hmax ⟨y, subset_closure hyK, rfl⟩
  have hmem := OrderL2.memLp_top_of_ae_norm_bound f _ hbound
  refine ⟨hmem, le_antisymm ?_ ?_⟩
  · have haef := OrderL2.ae_norm_le_essential f hmem
    have haeu : ∀ᵐ y ∂volume.restrict K, ‖u y‖ ≤ (eLpNorm f (⊤ : ENNReal) W.measure).toReal := by
      filter_upwards [W.ae_iff.mp hrep, W.ae_iff.mp haef] with y hy hf
      rwa [← hy]
    rw [← he]
    exact StatementAudit.closure_norm_le_of_ae ho hu haeu x hx
  · have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (OrderL2.eLpNorm_top_of_ae_norm_bound f _ hbound)
    simpa only [ENNReal.toReal_ofReal hM] using h

end HotSpots.WeightedSobolev
