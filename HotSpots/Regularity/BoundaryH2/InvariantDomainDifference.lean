import HotSpots.Regularity.BoundaryH2.RawWeakDifference
import Mathlib.MeasureTheory.Function.L2Space

/-! Exact discrete integration by parts on a translation-invariant domain,
including vector-valued L2 data and the physical half space. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.InvariantDifference
variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {D : Set (Space d)} (v : Space d)
  (hD : ∀ h : ℝ, Translation.domain (h • v) D = D)

include hD

theorem preserving (h : ℝ) :
    MeasurePreserving (fun x => x + h • v) (volume.restrict D) (volume.restrict D) := by
  simpa only [hD h] using Translation.preserving (h • v) D

def shift (h : ℝ) : Lp E 2 (volume.restrict D) →ₗᵢ[ℝ] Lp E 2 (volume.restrict D) :=
  Lp.compMeasurePreservingₗᵢ ℝ (fun x => x + h • v) (preserving v hD h)

theorem shift_ae (h : ℝ) (f : Lp E 2 (volume.restrict D)) :
    shift v hD h f =ᵐ[volume.restrict D] fun x => f (x + h • v) :=
  Lp.coeFn_compMeasurePreserving f (preserving v hD h)

theorem shift_shift (h t : ℝ) (f : Lp E 2 (volume.restrict D)) :
    shift v hD h (shift v hD t f) = shift v hD (h + t) f := by
  apply Lp.ext
  filter_upwards [shift_ae v hD h (shift v hD t f),
    (preserving v hD h).quasiMeasurePreserving.ae_eq (shift_ae v hD t f),
    shift_ae v hD (h + t) f] with x h₁ h₂ h₃
  simp only [Function.comp_def] at h₂
  rw [h₁, h₂, h₃]
  congr 1
  module

theorem shift_zero (f : Lp E 2 (volume.restrict D)) : shift v hD 0 f = f := by
  apply Lp.ext
  simpa only [zero_smul, add_zero] using shift_ae v hD 0 f

theorem inner_shift (h : ℝ) (f g : Lp E 2 (volume.restrict D)) :
    inner ℝ (shift v hD h f) g = inner ℝ f (shift v hD (-h) g) := by
  have he := (shift v hD h).inner_map_map f (shift v hD (-h) g)
  simpa only [shift_shift, add_neg_cancel, shift_zero] using he

def difference (h : ℝ) (f : Lp E 2 (volume.restrict D)) : Lp E 2 (volume.restrict D) :=
  h⁻¹ • (shift v hD h f - f)

theorem difference_ae (h : ℝ) (f : Lp E 2 (volume.restrict D)) :
    difference v hD h f =ᵐ[volume.restrict D] WeakDifference.raw v h (f : Space d → E) := by
  filter_upwards [Lp.coeFn_smul h⁻¹ (shift v hD h f - f),
    Lp.coeFn_sub (shift v hD h f) f, shift_ae v hD h f] with x h₁ h₂ h₃
  change (h⁻¹ • (shift v hD h f - f)) x = _
  rw [h₁, Pi.smul_apply, h₂, Pi.sub_apply, h₃]
  rfl

theorem inner_difference (h : ℝ) (f g : Lp E 2 (volume.restrict D)) :
    inner ℝ (difference v hD h f) g = -inner ℝ f (difference v hD (-h) g) := by
  simp only [difference, real_inner_smul_left, real_inner_smul_right, inner_sub_left,
    inner_sub_right, inner_shift, neg_inv]
  ring

theorem integral_difference (h : ℝ) (f g : Lp E 2 (volume.restrict D)) :
    (∫ x in D, inner ℝ (WeakDifference.raw v h (f : Space d → E) x) (g x)) =
      -(∫ x in D, inner ℝ (f x) (WeakDifference.raw v (-h) (g : Space d → E) x)) := by
  have he := inner_difference v hD h f g
  rw [L2.inner_def, L2.inner_def] at he
  convert he using 1
  · apply integral_congr_ae
    filter_upwards [difference_ae v hD h f] with x hx
    rw [hx]
  · congr 1
    apply integral_congr_ae
    filter_upwards [difference_ae v hD (-h) g] with x hx
    rw [hx]

theorem raw_memLp (h : ℝ) {f : Space d → E} (hf : MemLp f 2 (volume.restrict D)) :
    MemLp (WeakDifference.raw v h f) 2 (volume.restrict D) :=
  ((hf.comp_measurePreserving (preserving v hD h)).sub hf).const_smul h⁻¹

theorem raw_congr (h : ℝ) {f g : Space d → E} (he : f =ᵐ[volume.restrict D] g) :
    WeakDifference.raw v h f =ᵐ[volume.restrict D] WeakDifference.raw v h g := by
  filter_upwards [he, (preserving v hD h).quasiMeasurePreserving.ae_eq he] with x hx hy
  simp only [Function.comp_def] at hy
  simp only [WeakDifference.raw, hx, hy]

theorem integral_raw (h : ℝ) {f g : Space d → E}
    (hf : MemLp f 2 (volume.restrict D)) (hg : MemLp g 2 (volume.restrict D)) :
    (∫ x in D, inner ℝ (WeakDifference.raw v h f x) (g x)) =
      -(∫ x in D, inner ℝ (f x) (WeakDifference.raw v (-h) g x)) := by
  have he := integral_difference v hD h (hf.toLp f) (hg.toLp g)
  convert he using 1
  · apply integral_congr_ae
    filter_upwards [raw_congr v hD h hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
    rw [hx, hy]
  · congr 1
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp, raw_congr v hD (-h) hg.coeFn_toLp] with x hx hy
    rw [hx, hy]

end HotSpots.InvariantDifference
