import HotSpots.Foundations.BoxChartGeometry
import HotSpots.Foundations.FiniteDomainCkExtension
import HotSpots.Foundations.CompactArrayContinuousLimit

/-! The finite extension and elementary embedding unit: literal boxes and
finite graph-coordinate covers, with actual operators and closure uniqueness. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set

namespace HotSpots
variable {n k m : ℕ} {ι : Type*} [Fintype ι] {D : Set (Space (n + 1))}

theorem finite_chart_ck_extension (hD : IsOpen D) (hbD : Bornology.IsBounded D)
    (T : ι → SmoothVolumeChart (n + 1)) (b : ι → Bool) (r R : ι → ℝ)
    (hr : ∀ i, 0 < r i) (hrR : ∀ i, r i < R i)
    (hcover : closure D ⊆ ⋃ i, (T i).homeomorph.symm ⁻¹' Rectangles.fullBox (n + 1) (r i))
    (heq : ∀ i x, x ∈ Rectangles.fullBox (n + 1) (R i) →
      ((T i).homeomorph x ∈ D ↔ if b i then 0 < x (Fin.last n) else True))
    (hm : n + 1 + k ≤ m) : Nonempty (WeakArray.CkExtensionData D D k m) := by
  let C := FiniteBoxChartCover.of_local_equations T b r R hr hrR hcover heq
  obtain ⟨E⟩ := C.global_ck_extension hD hbD k
  exact ⟨E.higherOrder hm⟩

theorem finite_chart_local_ck_extension (C : FiniteBoxChartCover ι n D)
    (hD : IsOpen D) (hbD : Bornology.IsBounded D) (k : ℕ) :
    Nonempty (FiniteBoxChartCover.CkExtension C k) := C.exists_ck_extension hD hbD k

end HotSpots
