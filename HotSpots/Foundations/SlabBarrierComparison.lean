import HotSpots.Foundations.SlabMixedComparison
import HotSpots.Foundations.Basic

/-! Two-sided weak barriers and their upgrade to continuous closure representatives. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter

namespace HotSpots.Cylinder

open WeightedSobolev

variable {n : ℕ} {a b : ℝ} {B : Set (Space n)}
  (hab : a < b) (ho : IsOpen B) (hb : Bornology.IsBounded B)
  (hc : Convex ℝ B) (hn : B.Nonempty) (W : Weight (slab a b B))
  {ell lam H : ℝ} (hlam : lam < ell) (hH : 0 ≤ H)
  (hgap : ∀ v : graph W, weightedSlabTrace hab ho hb hc hn false W v = 0 →
    ell * ‖scalarMap W v‖ ^ 2 ≤ energy W v v)
  (q : graph W)
  (hqtrace : ∀ᵐ y ∂volume.restrict B, 1 ≤ weightedSlabTrace hab ho hb hc hn false W q y)
  (hqweak : ∀ v : graph W, (∀ᵐ z ∂W.measure, 0 ≤ scalarMap W v z) →
    weightedSlabTrace hab ho hb hc hn false W v = 0 →
    0 ≤ energy W q v - lam * inner ℝ (scalarMap W q) (scalarMap W v))

include hlam hH hgap hqtrace hqweak

theorem slab_barrier_upper (F : graph W)
    (hFtrace : ∀ᵐ y ∂volume.restrict B, weightedSlabTrace hab ho hb hc hn false W F y ≤ H)
    (hFweak : ∀ v : graph W, weightedSlabTrace hab ho hb hc hn false W v = 0 →
      energy W F v = lam * inner ℝ (scalarMap W F) (scalarMap W v)) :
    ∀ᵐ z ∂volume.restrict (slab a b B), scalarMap W F z ≤ H * scalarMap W q z := by
  let T := weightedSlabTrace hab ho hb hc hn false W
  have ht : ∀ᵐ y ∂volume.restrict B, 0 ≤ T (H • q - F) y := by
    simp only [map_sub, map_smul]
    filter_upwards [Lp.coeFn_sub (H • T q) (T F), Lp.coeFn_smul H (T q), hqtrace, hFtrace]
      with y hsub hsm hq hF
    rw [hsub, Pi.sub_apply, hsm, Pi.smul_apply, smul_eq_mul]
    have h := mul_le_mul_of_nonneg_left hq hH
    nlinarith
  have hw (v : graph W) (hv : ∀ᵐ z ∂W.measure, 0 ≤ scalarMap W v z)
      (hv0 : T v = 0) :
      0 ≤ energy W (H • q - F) v - lam * inner ℝ (scalarMap W (H • q - F)) (scalarMap W v) := by
    have hqv := hqweak v hv hv0
    have hFv := hFweak v hv0
    have he : energy W (H • q - F) v = H * energy W q v - energy W F v := by
      simp only [energy, map_sub, map_smul, inner_sub_left, real_inner_smul_left]
    rw [he, map_sub, map_smul, inner_sub_left, real_inner_smul_left, hFv]
    nlinarith [mul_nonneg hH hqv]
  have h := slab_mixed_comparison hab ho hb hc hn W hlam hgap (H • q - F) ht hw
  simp only [map_sub, map_smul] at h
  filter_upwards [h, W.ae_iff.mp (Lp.coeFn_sub (H • scalarMap W q) (scalarMap W F)),
    W.ae_iff.mp (Lp.coeFn_smul H (scalarMap W q))] with z hz hsub hsm
  rw [hsub, Pi.sub_apply, hsm, Pi.smul_apply, smul_eq_mul] at hz
  linarith

theorem slab_barrier_abs (F : graph W)
    (hFtrace : ∀ᵐ y ∂volume.restrict B, |weightedSlabTrace hab ho hb hc hn false W F y| ≤ H)
    (hFweak : ∀ v : graph W, weightedSlabTrace hab ho hb hc hn false W v = 0 →
      energy W F v = lam * inner ℝ (scalarMap W F) (scalarMap W v)) :
    ∀ᵐ z ∂volume.restrict (slab a b B), |scalarMap W F z| ≤ H * scalarMap W q z := by
  have hu := slab_barrier_upper hab ho hb hc hn W hlam hH hgap q hqtrace hqweak F
    (hFtrace.mono fun y hy => (le_abs_self _).trans hy) hFweak
  have ht : ∀ᵐ y ∂volume.restrict B,
      weightedSlabTrace hab ho hb hc hn false W (-F) y ≤ H := by
    rw [map_neg]
    filter_upwards [hFtrace, Lp.coeFn_neg (weightedSlabTrace hab ho hb hc hn false W F)]
      with y hy he
    rw [he, Pi.neg_apply]
    exact (neg_le_abs _).trans hy
  have hw (v : graph W) (hv0 : weightedSlabTrace hab ho hb hc hn false W v = 0) :
      energy W (-F) v = lam * inner ℝ (scalarMap W (-F)) (scalarMap W v) := by
    simpa only [energy, map_neg, inner_neg_left, mul_neg] using congrArg Neg.neg (hFweak v hv0)
  have hl := slab_barrier_upper hab ho hb hc hn W hlam hH hgap q hqtrace hqweak (-F) ht hw
  rw [map_neg] at hl
  filter_upwards [hu, hl, W.ae_iff.mp (Lp.coeFn_neg (scalarMap W F))] with z hz hlz he
  rw [he, Pi.neg_apply] at hlz
  exact abs_le.mpr ⟨by linarith, hz⟩

end HotSpots.Cylinder

namespace HotSpots.StatementAudit

theorem closure_le_of_ae {d : ℕ} {K : Set (Space d)} {f g : Space d → ℝ}
    (ho : IsOpen K) (hf : ContinuousOn f (closure K)) (hg : ContinuousOn g (closure K))
    (h : ∀ᵐ z ∂volume.restrict K, f z ≤ g z) : ∀ z ∈ closure K, f z ≤ g z := by
  have he := continuous_representatives_agree ho hf (hf.inf' hg)
    (h.mono fun z hz => (min_eq_left hz).symm)
  exact fun z hz => (he hz).trans_le (min_le_right _ _)

end HotSpots.StatementAudit
