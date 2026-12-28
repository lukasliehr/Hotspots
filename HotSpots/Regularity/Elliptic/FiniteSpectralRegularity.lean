import HotSpots.Regularity.Elliptic.FiniteSpectralPowers
import HotSpots.Regularity.Elliptic.NeumannFiniteEstimate

/-! Finite sums of actual Neumann eigenvectors have every finite even
Sobolev order. The bound uses exactly the finite list of spectral-power
L2 norms, obtained by elliptic regularity and the actual self-testing identity. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
open MeasureTheory Set Filter
open scoped ContDiff

namespace HotSpots
open WeakArray WeightedSobolev
variable {n : ℕ} {ι : Type*} [Fintype ι] {D : Set (Space (n + 1))}
  {w : Space (n + 1) → ℝ}

theorem FiniteBoxAtlas.finite_spectral_estimate (C : FiniteBoxAtlas ι n D)
    (hD : IsOpen D) (hbD : Bornology.IsBounded D)
    (hw : ContDiff ℝ ∞ w) (hp : ∀ x, 0 < w x)
    (W : Weight D) (hdensity : (fun x => (W.density x : ℝ)) =ᵐ[volume.restrict D] w)
    (s : CompactSpectrum.OrderedData (Variational.resolvent (WeightedSobolev.scalarMap W)))
    (r : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (S : Finset ℕ) (c : ℕ → ℝ), ∃ U : WeakArray.graph D (2 * r),
      WeakArray.scalarMap D (2 * r) U = W.toBase ℝ (WeightedSobolev.scalarMap W (finitePower W s S c 0)) ∧
      ‖U‖ ≤ M * ∑ j ∈ Finset.range (r + 1), ‖WeightedSobolev.scalarMap W (finitePower W s S c j)‖ := by
  induction r with
  | zero =>
    have hraw (f : WeightedSobolev.ScalarL2 W) : RawOrder D 0 (W.toBase ℝ f) :=
      rawOrder_zero hD (Lp.memLp _)
    obtain ⟨M, hM, h⟩ := @exists_bounded_lift (WeightedSobolev.ScalarL2 W) inferInstance inferInstance inferInstance
      (n + 1) 0 D hD (W.toBase ℝ) hraw
    refine ⟨M, hM, ?_⟩
    intro S c
    simpa only [Nat.mul_zero, Nat.zero_add, Finset.sum_range_one] using
      h (WeightedSobolev.scalarMap W (finitePower W s S c 0))
  | succ r ih =>
    obtain ⟨K, hK, hreg⟩ := C.neumann_finite_estimate hD hbD hw hp (2 * r)
    obtain ⟨M, hM, hprev⟩ := ih
    let B := ‖toBaseGraph W‖
    have hB : 0 ≤ B := norm_nonneg (toBaseGraph W)
    refine ⟨K * (2 * B + M), mul_nonneg hK (add_nonneg (mul_nonneg (by norm_num) hB) hM), ?_⟩
    intro S c
    let c' : ℕ → ℝ := fun i => c i * Variational.formValue (WeightedSobolev.scalarMap W) s i
    obtain ⟨P, hP, hPn⟩ := hprev S c'
    have hPe : WeakArray.scalarMap D (2 * r) P =
        W.toBase ℝ (WeightedSobolev.scalarMap W (finitePower W s S c 1)) := by
      simpa only [c', finitePower_shift, Nat.zero_add] using hP
    have hPbound : ‖P‖ ≤ M * ∑ j ∈ Finset.range (r + 1),
        ‖WeightedSobolev.scalarMap W (finitePower W s S c (j + 1))‖ := by
      simpa only [c', finitePower_shift] using hPn
    let u := toBaseGraph W (finitePower W s S c 0)
    have heq : NeumannEquation D w (Sobolev.gradientMap D u) (WeakArray.scalarMap D (2 * r) P) := by
      rw [hPe]
      exact finitePower_neumann W s hdensity S c 0
    obtain ⟨U, hU, hUn⟩ := hreg u P heq
    have horder : 2 * (r + 1) = 2 * r + 2 := by omega
    rw [horder]
    refine ⟨U, hU, ?_⟩
    let a : ℕ → ℝ := fun j => ‖WeightedSobolev.scalarMap W (finitePower W s S c j)‖
    let total := ∑ j ∈ Finset.range (r + 2), a j
    have ha (j : ℕ) : 0 ≤ a j := norm_nonneg _
    have ha0 : a 0 ≤ total := Finset.single_le_sum (fun j _ => ha j) (by simp)
    have ha1 : a 1 ≤ total := Finset.single_le_sum (fun j _ => ha j) (by simp)
    have hshift : (∑ j ∈ Finset.range (r + 1), a (j + 1)) ≤ total := by
      have he : total = (∑ j ∈ Finset.range (r + 1), a (j + 1)) + a 0 := by
        exact Finset.sum_range_succ' a (r + 1)
      rw [he]
      exact le_add_of_nonneg_right (ha 0)
    have hu : ‖u‖ ≤ B * (a 0 + a 1) :=
      ((toBaseGraph W).le_opNorm (finitePower W s S c 0)).trans
        (mul_le_mul_of_nonneg_left (finitePower_norm_le W s S c 0) hB)
    have hu' : ‖u‖ ≤ (2 * B) * total := hu.trans (by
      calc B * (a 0 + a 1) ≤ B * (total + total) := mul_le_mul_of_nonneg_left (add_le_add ha0 ha1) hB
           _ = (2 * B) * total := by ring)
    have hP' : ‖P‖ ≤ M * total := hPbound.trans (mul_le_mul_of_nonneg_left hshift hM)
    calc
      ‖U‖ ≤ K * (‖u‖ + ‖P‖) := hUn
      _ ≤ K * ((2 * B) * total + M * total) := mul_le_mul_of_nonneg_left (add_le_add hu' hP') hK
      _ = K * (2 * B + M) * total := by ring

theorem regular_sublevel_finite_spectral_estimate {q : Space (n + 1) → ℝ} {c : ℝ}
    (hq : ContDiff ℝ ∞ q) (hb : Bornology.IsBounded {y | q y < c})
    (hr : ∀ x, q x = c → gradient q x ≠ 0)
    (hw : ContDiff ℝ ∞ w) (hp : ∀ x, 0 < w x)
    (W : Weight {y | q y < c})
    (hdensity : (fun x => (W.density x : ℝ)) =ᵐ[volume.restrict {y | q y < c}] w)
    (s : CompactSpectrum.OrderedData (Variational.resolvent (WeightedSobolev.scalarMap W))) (r : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (S : Finset ℕ) (a : ℕ → ℝ), ∃ U : WeakArray.graph {y | q y < c} (2 * r),
      WeakArray.scalarMap _ (2 * r) U = W.toBase ℝ (WeightedSobolev.scalarMap W (finitePower W s S a 0)) ∧
      ‖U‖ ≤ M * ∑ j ∈ Finset.range (r + 1), ‖WeightedSobolev.scalarMap W (finitePower W s S a j)‖ := by
  obtain ⟨k, ⟨C⟩⟩ := exists_regular_sublevel_atlas hq hb hr
  exact C.finite_spectral_estimate (isOpen_lt hq.continuous continuous_const) hb hw hp W hdensity s r

end HotSpots
