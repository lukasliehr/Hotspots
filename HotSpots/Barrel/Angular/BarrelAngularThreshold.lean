import HotSpots.Barrel.Geometry.BarrelRadius
import Mathlib.Topology.Order.LiminfLimsup

/-! The precise barrel angular threshold and its eventual strict separation
from any eigenvalue family with the stated finite upper limit. -/

noncomputable section
set_option autoImplicit false
open Set Filter
open scoped Topology ENNReal

namespace HotSpots.Barrel

def angularThreshold (T : ℝ) (p : ℕ) : ℝ := ((p : ℝ) - 1) / (2 * T * p)

theorem angularThreshold_eq {T : ℝ} (hT : 0 < T) {p : ℕ} (hp : 0 < p) :
    angularThreshold T p = 1 / (2 * T) - (1 / (2 * T)) / (p : ℝ) := by
  have hp' : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hp)
  unfold angularThreshold
  field_simp

theorem angularThreshold_sqrt {T : ℝ} (hT : 0 < T) {p : ℕ} (hp : 0 < p) :
    ((p : ℝ) - 1) / (Real.sqrt (2 * T * p)) ^ 2 = angularThreshold T p := by
  rw [Real.sq_sqrt (by positivity)]
  rfl

theorem angularThreshold_tendsto {T : ℝ} (hT : 0 < T) :
    Tendsto (angularThreshold T) atTop (𝓝 (1 / (2 * T))) := by
  have h := (tendsto_const_nhds (x := 1 / (2 * T))).sub
    (tendsto_const_div_atTop_nhds_zero_nat (1 / (2 * T)))
  simp only [sub_zero] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1] with p hp
  exact (angularThreshold_eq hT (by omega)).symm

theorem angularThreshold_eventual_separation {T lam : ℝ} (hT : 0 < T)
    (hsep : 2 * T * lam < 1) {μ : ℕ → ℝ}
    (hlim : ∀ ε > 0, ∀ᶠ p in atTop, μ p < lam + ε) :
    ∃ d : ℝ, 0 < d ∧ d = 1 / (2 * T) - lam ∧
      ∀ᶠ p in atTop, 0 < p ∧ μ p < lam + d / 3 ∧
        (1 / (2 * T)) / (p : ℝ) < d / 3 ∧ μ p < angularThreshold T p ∧
          μ p + d / 3 < angularThreshold T p := by
  let d := 1 / (2 * T) - lam
  have ht : 0 < 2 * T := by positivity
  have hd : 0 < d := by
    apply sub_pos.mpr
    apply (lt_div_iff₀ ht).mpr
    nlinarith
  refine ⟨d, hd, rfl, ?_⟩
  have herr := (tendsto_const_div_atTop_nhds_zero_nat (1 / (2 * T))).eventually
    (eventually_lt_nhds (show 0 < d / 3 by positivity))
  filter_upwards [hlim (d / 3) (by positivity), herr, eventually_ge_atTop 1] with p hμ he hp
  have hp₀ : 0 < p := by omega
  refine ⟨hp₀, hμ, he, ?_, ?_⟩
  · rw [angularThreshold_eq hT hp₀]
    dsimp [d] at hμ he
    linarith
  rw [angularThreshold_eq hT hp₀]
  dsimp [d] at hμ he ⊢
  linarith

theorem angularThreshold_eventual_of_limsup {T lam : ℝ} (hT : 0 < T) (hsep : 2 * T * lam < 1)
    {μ : ℕ → ℝ} (hb : IsBoundedUnder (· ≤ ·) atTop μ) (hlim : limsup μ atTop ≤ lam) :
    ∀ᶠ p in atTop, 0 < p ∧ μ p < angularThreshold T p := by
  obtain ⟨d, hd, he, ht⟩ := angularThreshold_eventual_separation hT hsep
    (fun ε hε => eventually_lt_add_pos_of_limsup_le hb hlim hε)
  exact ht.mono fun _ h => ⟨h.1, h.2.2.2.1⟩

theorem angularThreshold_eventual_of_extended_limsup {T lam : ℝ} (hT : 0 < T)
    (hlam : 0 ≤ lam) (hsep : 2 * T * lam < 1) {μ : ℕ → ℝ}
    (hlim : limsup (fun p => ENNReal.ofReal (μ p)) atTop ≤ ENNReal.ofReal lam) :
    ∀ᶠ p in atTop, 0 < p ∧ μ p < angularThreshold T p := by
  obtain ⟨d, hd, he, ht⟩ := angularThreshold_eventual_separation hT hsep (μ := μ) (by
    intro ε hε
    have hpos : 0 < lam + ε := by linarith
    have hlt : ENNReal.ofReal lam < ENNReal.ofReal (lam + ε) :=
      (ENNReal.ofReal_lt_ofReal_iff hpos).mpr (by linarith)
    exact (eventually_lt_of_limsup_lt (hlim.trans_lt hlt)).mono fun _ h =>
      (ENNReal.ofReal_lt_ofReal_iff hpos).mp h)
  exact ht.mono fun _ h => ⟨h.1, h.2.2.2.1⟩

end HotSpots.Barrel
