import HotSpots.Regularity.BoundaryH2.InteriorCutoff
import HotSpots.Regularity.Extension.SmoothTestAlgebra
import HotSpots.Sobolev.Calculus.LocalC1Multiplier

/-! The literal compact interior difference test in every coordinate. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.InteriorDifference
variable {n : ℕ} {s R h : ℝ}
open Rectangles WeakDifference

def value (s : ℝ) (η : SmoothCutoff.Coefficient (n + 1)) (a : Fin (n + 1)) (h : ℝ)
    (u : Space (n + 1) → ℝ) : Space (n + 1) → ℝ :=
  (interiorBox n s).indicator (fun x => η x ^ 2 * raw (EuclideanSpace.single a 1) h u x)

def derivative (s : ℝ) (η : SmoothCutoff.Coefficient (n + 1)) (a : Fin (n + 1)) (h : ℝ)
    (u : Space (n + 1) → ℝ) (G : Space (n + 1) → Space (n + 1)) : Space (n + 1) → Space (n + 1) :=
  (interiorBox n s).indicator (fun x => η x ^ 2 • raw (EuclideanSpace.single a 1) h G x +
    (2 * η x * raw (EuclideanSpace.single a 1) h u x) • gradient η x)

theorem gradient_square (η : SmoothCutoff.Coefficient (n + 1)) (x : Space (n + 1)) :
    gradient (SmoothWeakArray.mul η η) x = (2 * η x) • gradient η x := by
  change gradient (fun y => η y * η y) x = _
  rw [gradient_mul_at (η.smooth.differentiable (by simp) x) (η.smooth.differentiable (by simp) x)]
  module

theorem value_weak (hs : 0 < s) (hsmall : s + |h| < R)
    (η : SmoothCutoff.Coefficient (n + 1)) (hη : tsupport η ⊆ fullBox (n + 1) s)
    (a : Fin (n + 1))
    {u : Space (n + 1) → ℝ} {G : Space (n + 1) → Space (n + 1)}
    (hu : HasH1Gradient (interiorBox n R) u G) :
    HasH1Gradient (wholeSpace n) (value s η a h u) (derivative s η a h u G) := by
  have hsR : s < R := by linarith [abs_nonneg h]
  have hw := WeakDifference.hasH1Gradient hu (EuclideanSpace.single a 1) h
    (box_subset (interiorLower_antitone hsR.le) (fun _ => hsR.le)) (interiorBox_shift hs hsmall a)
  have he := cutoff_wholeSpace hs (SmoothWeakArray.mul η η)
    (SmoothWeakArray.mul_tsupport η η |>.trans hη) hw
  apply he.congr (Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_)
  · by_cases hx : x ∈ interiorBox n s
    · simp only [value, indicator_of_mem hx, SmoothWeakArray.mul, pow_two]
    · simp only [value, indicator_of_notMem hx]
  · by_cases hx : x ∈ interiorBox n s
    · simp only [derivative, indicator_of_mem hx]
      change (η x * η x) • raw (EuclideanSpace.single a 1) h G x +
          raw (EuclideanSpace.single a 1) h u x • gradient (SmoothWeakArray.mul η η) x = _
      rw [gradient_square]
      simp only [pow_two]
      module
    · simp only [derivative, indicator_of_notMem hx]

theorem value_support (η : SmoothCutoff.Coefficient (n + 1)) (a : Fin (n + 1)) (h s : ℝ)
    (u : Space (n + 1) → ℝ) :
    ∀ x, x ∉ tsupport η → value s η a h u x = 0 := by
  intro x hx
  by_cases hm : x ∈ interiorBox n s
  · simp only [value, indicator_of_mem hm, image_eq_zero_of_notMem_tsupport hx, zero_pow (by decide : 2 ≠ 0), zero_mul]
  · exact indicator_of_notMem hm _

def test (s : ℝ) (η : SmoothCutoff.Coefficient (n + 1)) (a : Fin (n + 1)) (h : ℝ)
    (u : Space (n + 1) → ℝ) : Space (n + 1) → ℝ := -raw (EuclideanSpace.single a 1) (-h) (value s η a h u)

def testDerivative (s : ℝ) (η : SmoothCutoff.Coefficient (n + 1)) (a : Fin (n + 1)) (h : ℝ)
    (u : Space (n + 1) → ℝ) (G : Space (n + 1) → Space (n + 1)) : Space (n + 1) → Space (n + 1) :=
  -raw (EuclideanSpace.single a 1) (-h) (derivative s η a h u G)

theorem test_weak (hs : 0 < s) (hsmall : s + |h| < R)
    (η : SmoothCutoff.Coefficient (n + 1)) (hη : tsupport η ⊆ fullBox (n + 1) s)
    (a : Fin (n + 1))
    {u : Space (n + 1) → ℝ} {G : Space (n + 1) → Space (n + 1)}
    (hu : HasH1Gradient (interiorBox n R) u G) :
    HasH1Gradient (wholeSpace n) (test s η a h u) (testDerivative s η a h u G) := by
  exact (WeakDifference.hasH1Gradient (value_weak hs hsmall η hη a hu)
    (EuclideanSpace.single a 1) (-h) Subset.rfl (by rw [wholeSpace_shift a (-h)])).neg

theorem test_support (hs : 0 < s) (hsmall : s + |h| < R)
    (η : SmoothCutoff.Coefficient (n + 1)) (hη : tsupport η ⊆ fullBox (n + 1) s)
    (a : Fin (n + 1)) (u : Space (n + 1) → ℝ) :
    ∃ K : Set (Space (n + 1)), IsCompact K ∧ K ⊆ fullBox (n + 1) R ∧
      ∀ᵐ x ∂volume.restrict (wholeSpace n), x ∉ K → test s η a h u x = 0 := by
  let K := tsupport η ∪ Translation.domain ((-h) • EuclideanSpace.single a 1) (tsupport η)
  have hc : IsCompact K := η.compact.union
    ((Homeomorph.addRight ((-h) • EuclideanSpace.single a 1)).isCompact_preimage.mpr η.compact)
  refine ⟨K, hc, ?_, ?_⟩
  · intro x hx
    have hsR : s < R := by linarith [abs_nonneg h]
    rcases hx with hx | hx
    · exact box_subset (fun _ => neg_le_neg hsR.le) (fun _ => hsR.le) (hη hx)
    · have he := fullBox_shift hsmall a (hη hx)
      have hid : (x + (-h) • EuclideanSpace.single a 1) + h • EuclideanSpace.single a 1 = x := by module
      change (x + (-h) • EuclideanSpace.single a 1) + h • EuclideanSpace.single a 1 ∈ fullBox (n + 1) R at he
      rwa [hid] at he
  · have he := WeakDifference.ae_zero_off (EuclideanSpace.single a 1) (-h)
      (D := wholeSpace n) (by rw [wholeSpace_shift a (-h)])
      (Eventually.of_forall (value_support η a h s u))
    filter_upwards [he] with x hx
    intro hn
    change -raw (EuclideanSpace.single a 1) (-h) (value s η a h u) x = 0
    rw [hx hn, neg_zero]

end HotSpots.InteriorDifference
