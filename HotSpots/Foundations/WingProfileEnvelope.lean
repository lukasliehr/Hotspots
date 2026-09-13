import HotSpots.Foundations.WingHeatGeometry

/-! Core and clipping bounds assemble over the entire closed wing cylinder. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open MeasureTheory Set Filter Metric
open scoped NNReal
namespace HotSpots.Wing
open Cylinder WeakTransport

theorem abs_le_sub_add (a b : ℝ) : |a| ≤ |a - b| + |b| := by
  simpa only [sub_add_cancel] using abs_add_le (a - b) b

theorem bound_from_parts {n : ℕ} {m : ℝ} {F : Space (n + 1) → ℝ} {g : Space n → ℝ}
    (hcore : ∀ a ∈ Icc (-4 : ℝ) 4, ∀ y ∈ closedBall (0 : Space n) (2 * Real.sqrt n),
      |F (point n (a, y))| ≤ g y)
    (hright : ∀ z ∈ Icc 0 (length m), ∀ y ∈ closedBall (0 : Space n) (2 * Real.sqrt n),
      |F (point n (4 + z, y))| ≤ g y)
    (hleft : ∀ z ∈ Icc 0 (length m), ∀ y ∈ closedBall (0 : Space n) (2 * Real.sqrt n),
      |F (point n (-4 - z, y))| ≤ g y) :
    ∀ x ∈ closure (domain n m), |F x| ≤ g (transverse n x) := by
  intro x hx
  have hcoord := closure_slab_coordinates n (-4 - length m) (4 + length m) (2 * Real.sqrt n) hx
  change axial n x ∈ Icc (-4 - length m) (4 + length m) ∧
    transverse n x ∈ closedBall (0 : Space n) (2 * Real.sqrt n) at hcoord
  have hpoint : point n (axial n x, transverse n x) = x := point_coordinate n x
  by_cases hp : 4 ≤ axial n x
  · have hz : axial n x - 4 ∈ Icc 0 (length m) := ⟨by linarith, by linarith [hcoord.1.2]⟩
    have hh := hright _ hz _ hcoord.2
    simpa only [add_sub_cancel, hpoint] using hh
  · by_cases hm : axial n x ≤ -4
    · have hz : -axial n x - 4 ∈ Icc 0 (length m) := ⟨by linarith, by linarith [hcoord.1.1]⟩
      have hh := hleft _ hz _ hcoord.2
      rw [show -4 - (-axial n x - 4) = axial n x by ring, hpoint] at hh
      exact hh
    · have hh := hcore (axial n x) ⟨by linarith, by linarith⟩ _ hcoord.2
      rwa [hpoint] at hh

theorem clipping_envelope {n : ℕ} {m c ε : ℝ} (hm : 0 < m) (hc : 0 ≤ c) (hε : 0 ≤ ε)
    {F : Space (n + 1) → ℝ} {q g : Space n → ℝ}
    (hq0 : ∀ y ∈ closedBall (0 : Space n) (2 * Real.sqrt n), 0 ≤ q y)
    (hcore : ∀ a ∈ Icc (-4 : ℝ) 4, ∀ y ∈ closedBall (0 : Space n) (2 * Real.sqrt n),
      |F (point n (a, y))| ≤ g y)
    (hclip : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ closedBall (0 : Space n) (2 * Real.sqrt n),
      q (Clipping.vector (Real.exp (-2 * c * t)) y) ≤ g y)
    (happrox : ∀ z ∈ Icc 0 (length m), ∀ y ∈ closedBall (0 : Space n) (2 * Real.sqrt n),
      |F (point n (4 + z, y)) - q (Clipping.vector (Real.exp (-2 * c * characteristicTime m z)) y)| ≤ ε ∧
      abs (|F (point n (-4 - z, y))| - |q (Clipping.vector (Real.exp (-2 * c * characteristicTime m z)) y)|) ≤ ε) :
    ∀ x ∈ closure (domain n m), |F x| ≤ g (transverse n x) + ε := by
  have htime {z : ℝ} (hz : z ∈ Icc 0 (length m)) : characteristicTime m z ∈ Icc (0 : ℝ) 1 :=
    ⟨characteristicTime_nonneg _ _, by simpa only [characteristicTime_length hm] using characteristicTime_le (m := m) hz⟩
  have hq {z : ℝ} (hz : z ∈ Icc 0 (length m)) {y : Space n}
      (hy : y ∈ closedBall (0 : Space n) (2 * Real.sqrt n)) :
      |q (Clipping.vector (Real.exp (-2 * c * characteristicTime m z)) y)| ≤ g y := by
    rw [abs_of_nonneg (hq0 _ (Clipping.preserves_closedBall (clipping_time_range hc (htime hz).1) hy))]
    exact hclip _ (htime hz) _ hy
  apply bound_from_parts (g := fun y => g y + ε)
  · intro a ha y hy
    exact (hcore a ha y hy).trans (le_add_of_nonneg_right hε)
  · intro z hz y hy
    have hh := (happrox z hz y hy).1
    have htri : |F (point n (4 + z, y))| ≤
        |F (point n (4 + z, y)) - q (Clipping.vector (Real.exp (-2 * c * characteristicTime m z)) y)| +
          |q (Clipping.vector (Real.exp (-2 * c * characteristicTime m z)) y)| := abs_le_sub_add _ _
    linarith only [htri, hh, hq hz hy]
  · intro z hz y hy
    have hh := (abs_le.mp (happrox z hz y hy).2).2
    linarith only [hh, hq hz hy]

end HotSpots.Wing
