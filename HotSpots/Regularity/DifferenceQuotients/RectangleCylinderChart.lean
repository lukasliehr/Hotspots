import HotSpots.Regularity.DifferenceQuotients.CoordinateRectangles
import HotSpots.Regularity.DifferenceQuotients.CylinderDifferenceIdentity
import HotSpots.Ratio.WeakOrthogonalPullback

/-! A coordinate permutation followed by an axial translation turns an actual
rectangle into a cylinder, with the chosen coordinate as its axis. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.Rectangles
variable {n : ℕ}

theorem axis_eq_single (n : ℕ) : Cylinder.axis n = EuclideanSpace.single 0 1 := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [Cylinder.axis]
  · simp [Cylinder.axis]

def coordinateSwap (a : Fin (n + 1)) : Space (n + 1) ≃ₗᵢ[ℝ] Space (n + 1) :=
  permute (Equiv.swap 0 a)

theorem coordinateSwap_axis (a : Fin (n + 1)) :
    coordinateSwap a (Cylinder.axis n) = EuclideanSpace.single a 1 := by
  rw [axis_eq_single]
  simpa only [coordinateSwap, permute_single, Equiv.swap_apply_left]

def chart (a : Fin (n + 1)) (lo : Fin (n + 1) → ℝ) : Space (n + 1) ≃ₜ Space (n + 1) :=
  (Homeomorph.addRight (lo a • Cylinder.axis n)).trans (coordinateSwap a).toHomeomorph

theorem chart_apply (a : Fin (n + 1)) (lo : Fin (n + 1) → ℝ) (x : Space (n + 1)) :
    chart a lo x = coordinateSwap a (x + lo a • Cylinder.axis n) := rfl

theorem chart_preserving (a : Fin (n + 1)) (lo : Fin (n + 1) → ℝ) :
    MeasurePreserving (chart a lo) volume volume :=
  (coordinateSwap a).measurePreserving.comp (measurePreserving_add_right volume (lo a • Cylinder.axis n))

theorem chart_add_axis (a : Fin (n + 1)) (lo : Fin (n + 1) → ℝ)
    (x : Space (n + 1)) (h : ℝ) :
    chart a lo (x + h • Cylinder.axis n) = chart a lo x + h • EuclideanSpace.single a 1 := by
  simp only [chart_apply, map_add, map_smul, coordinateSwap_axis]
  abel

def transverseLower (a : Fin (n + 1)) (lo : Fin (n + 1) → ℝ) : Fin n → ℝ :=
  fun i => lo (Equiv.swap 0 a i.succ)

def transverseUpper (a : Fin (n + 1)) (hi : Fin (n + 1) → ℝ) : Fin n → ℝ :=
  fun i => hi (Equiv.swap 0 a i.succ)

theorem translate_box (lo hi : Fin (n + 1) → ℝ) :
    (fun x => x + lo 0 • Cylinder.axis n) ⁻¹' box lo hi =
      Cylinder.domain (hi 0 - lo 0) (box (fun i => lo i.succ) (fun i => hi i.succ)) := by
  ext x
  change (∀ i, (x + lo 0 • Cylinder.axis n) i ∈ Ioo (lo i) (hi i)) ↔
    ((Cylinder.coordinate n x).1 ∈ Ioo 0 (hi 0 - lo 0) ∧
      (∀ i, (Cylinder.coordinate n x).2 i ∈ Ioo (lo i.succ) (hi i.succ)))
  rw [Fin.forall_fin_succ]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Cylinder.axis,
    Cylinder.point_head, Cylinder.point_tail, Cylinder.coordinate_head, Cylinder.coordinate_tail,
    mul_one, PiLp.zero_apply, mul_zero, add_zero, mem_Ioo]
  constructor
  · rintro ⟨h, ht⟩
    exact ⟨⟨by linarith [h.1], by linarith [h.2]⟩, ht⟩
  · rintro ⟨h, ht⟩
    exact ⟨⟨by linarith [h.1], by linarith [h.2]⟩, ht⟩

theorem chart_box (a : Fin (n + 1)) (lo hi : Fin (n + 1) → ℝ) :
    chart a lo ⁻¹' box lo hi = Cylinder.domain (hi a - lo a)
      (box (transverseLower a lo) (transverseUpper a hi)) := by
  change (fun x => coordinateSwap a (x + lo a • Cylinder.axis n)) ⁻¹' box lo hi = _
  rw [← Set.preimage_preimage, coordinateSwap, permute_box]
  have he := translate_box (lo ∘ Equiv.swap 0 a) (hi ∘ Equiv.swap 0 a)
  simpa only [Function.comp_def, Equiv.swap_apply_left, transverseLower, transverseUpper] using! he

end HotSpots.Rectangles
