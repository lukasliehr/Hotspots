import HotSpots.Regularity.BoundaryH2.LocalRawDifferenceBounds
import HotSpots.Regularity.BoundaryH2.InvariantDomainDifference

/-! The sharp difference bound for a half-space H1 function supported away
from artificial faces. It is deduced from the actual finite-box estimate. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.Rectangles
variable {n : ℕ}

theorem halfBox_subset_halfSpace {R : ℝ} (hR : 0 < R) : halfBox n R ⊆ halfSpace n := by
  rw [halfBox_eq_halfSpace_inter hR]
  exact inter_subset_left

theorem shift_support_subset {s r h : ℝ} (hsmall : s + |h| < r) (a : Fin (n + 1)) :
    fullBox (n + 1) s ∪ Translation.domain (h • EuclideanSpace.single a 1) (fullBox (n + 1) s) ⊆
      fullBox (n + 1) r := by
  intro x hx
  rcases hx with hx | hx
  · have hsr : s ≤ r := by linarith [abs_nonneg h]
    exact box_subset (fun _ => neg_le_neg hsr) (fun _ => hsr) hx
  · have hs : s + |-h| < r := by simpa only [abs_neg] using hsmall
    have he := fullBox_shift hs a hx
    have hid : (x + h • EuclideanSpace.single a 1) + (-h) • EuclideanSpace.single a 1 = x := by module
    change (x + h • EuclideanSpace.single a 1) + (-h) • EuclideanSpace.single a 1 ∈ fullBox (n + 1) r at he
    rwa [hid] at he

theorem halfSpace_raw_size_le {s h : ℝ} (hs : 0 < s) (hh : h ≠ 0)
    {f : Space (n + 1) → ℝ} {G : Space (n + 1) → Space (n + 1)}
    (hf : HasH1Gradient (halfSpace n) f G)
    (hz : ∀ᵐ x ∂volume.restrict (halfSpace n), x ∉ fullBox (n + 1) s → f x = 0)
    (a : Fin (n + 1)) (ha : a ≠ Fin.last n) :
    L2Raw.size (volume.restrict (halfSpace n)) (WeakDifference.raw (EuclideanSpace.single a 1) h f) ≤
      L2Raw.size (volume.restrict (halfSpace n)) G := by
  let r := s + |h| + 1
  let R := r + |h| + 1
  have hr : 0 < r := by dsimp [r]; linarith [abs_nonneg h]
  have hR : 0 < R := by dsimp [R]; linarith [abs_nonneg h]
  have hsr : s + |h| < r := by dsimp [r]; linarith
  have hrR : r + |h| < R := by dsimp [R]; linarith
  have hzraw := WeakDifference.ae_zero_off (EuclideanSpace.single a 1) h
    (by rw [halfSpace_shift a ha h]) hz
  have hsupport : ∀ᵐ x ∂volume.restrict (halfSpace n),
      x ∉ halfBox n r → WeakDifference.raw (EuclideanSpace.single a 1) h f x = 0 := by
    filter_upwards [hzraw, ae_restrict_mem (halfSpace_open n).measurableSet] with x hx hm
    intro hn
    apply hx
    intro he
    apply hn
    rw [halfBox_eq_halfSpace_inter hr]
    exact ⟨hm, shift_support_subset hsr a he⟩
  rw [L2Raw.supported_size (halfBox_open n r).measurableSet (halfBox_subset_halfSpace hr)
    (InvariantDifference.raw_memLp (EuclideanSpace.single a 1) (halfSpace_shift a ha) h hf.1) hsupport]
  exact (halfBox_raw_size_le hr hrR hh (hf.restrict (halfBox_subset_halfSpace hR)) a ha).trans
    (L2Raw.restrict_size_le (halfBox_subset_halfSpace hR) hf.2.1)

end HotSpots.Rectangles
