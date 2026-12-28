import HotSpots.Barrel.RadialSpectrum.BarrelPolynomialFamily

/-! A single integer threshold supplies every quantitative hypothesis.
The resulting family contains every subsequent integer fiber dimension. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal

namespace HotSpots.Barrel.PolynomialBase

structure SpectralTail {k : ℕ} {D : Set (Space k)} (B : PolynomialBase D) {T : ℝ} (hT : 0 < T) where
  start : ℕ
  positive : ∀ j, 0 < start + j
  large : ∀ j, 2 * B.M < ((start + j : ℕ) : ℝ)
  density : ∀ j, B.densityError (start + j) ≤ 1 / 2
  slope : ∀ j, (B.slope (T := T) (start + j) : ℝ) < 1
  gap : ∀ j, B.barrelValue hT (start + j) (positive j) (large j) < angularThreshold T (start + j)

variable {k : ℕ} {D : Set (Space k)} (B : PolynomialBase D) {T : ℝ} (hT : 0 < T)

theorem exists_spectralTail (hsep : 2 * T * B.value < 1) : Nonempty (SpectralTail B hT) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max (2 * B.M) 1)
  have hnpos : 0 < n := by
    have h : (1 : ℝ) < n := (le_max_right _ _).trans_lt hn
    exact_mod_cast (lt_trans (by norm_num : (0 : ℝ) < 1) h)
  have hnlarge : 2 * B.M < (n : ℝ) := (le_max_left _ _).trans_lt hn
  let p := fun j : ℕ => n + j
  have hp : ∀ j, 0 < p j := fun j => by dsimp only [p]; omega
  have hMp : ∀ j, 2 * B.M < (p j : ℝ) := fun j =>
    hnlarge.trans_le (Nat.cast_le.mpr (Nat.le_add_right n j))
  have ht : Tendsto p atTop atTop := by
    apply tendsto_atTop_mono (fun j => Nat.le_add_left j n) tendsto_id
  obtain ⟨J, hJ⟩ := eventually_atTop.mp (B.spectral_tail hT p hp hMp ht hsep)
  have hp' : ∀ j, 0 < n + J + j := fun j => by omega
  have hMp' : ∀ j, 2 * B.M < ((n + J + j : ℕ) : ℝ) := fun j =>
    hnlarge.trans_le (Nat.cast_le.mpr (by omega))
  refine ⟨⟨n + J, hp', hMp', ?_, ?_, ?_⟩⟩
  · intro j
    simpa only [p, Nat.add_assoc] using (hJ (J + j) (Nat.le_add_right J j)).1
  · intro j
    simpa only [p, Nat.add_assoc] using (hJ (J + j) (Nat.le_add_right J j)).2.1
  · intro j
    simpa only [p, Nat.add_assoc] using (hJ (J + j) (Nat.le_add_right J j)).2.2

namespace SpectralTail
variable {B : PolynomialBase D} {hT : 0 < T} (S : SpectralTail B hT)

theorem index_tendsto : Tendsto (fun j => S.start + j) atTop atTop :=
  tendsto_atTop_mono (fun j => Nat.le_add_left j S.start) tendsto_id

def family : RadialSpectralFamily B.weight B.domain.2.1 T :=
  B.radialFamily hT (fun j => S.start + j) S.positive S.large S.index_tendsto S.density S.slope S.gap

theorem upper : ∀ ε > 0, ∀ᶠ j in atTop, S.family.value j < B.value + ε :=
  B.barrel_value_upper (fun j => S.start + j) S.positive S.large S.index_tendsto hT

end SpectralTail
end HotSpots.Barrel.PolynomialBase
