import HotSpots.Spectrum.Forms.CylinderMixedSpectrum
import HotSpots.Core.Interval.WeightedGraphChange
import HotSpots.Core.Interval.FormSpectralComparison

/-! A change of bounded positive weight preserves the actual cylinder mixed trace kernel. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter

namespace HotSpots.Cylinder

open WeightedSobolev

variable {n : ℕ} {A : ℝ} {B : Set (Space n)} (hA : 0 < A) (ho : IsOpen B)
  (hb : Bornology.IsBounded B) (hc : Convex ℝ B) (hn : B.Nonempty)
  (w v : Weight (domain A B))

theorem changeWeight_mem_mixed (u : graph w) :
    changeWeight w v u ∈ mixedSpace hA ho hb hc hn v ↔ u ∈ mixedSpace hA ho hb hc hn w := by
  change trace hA ho hb hc hn false (toBaseGraph v (changeWeight w v u)) = 0 ↔
    trace hA ho hb hc hn false (toBaseGraph w u) = 0
  rw [changeWeight_toBase]

theorem changeWeight_map_mixed :
    (mixedSpace hA ho hb hc hn w).map (changeWeight w v).toLinearMap = mixedSpace hA ho hb hc hn v := by
  ext z
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact (changeWeight_mem_mixed hA ho hb hc hn w v u).mpr hu
  · intro hz
    refine ⟨(changeWeight w v).symm z, ?_, (changeWeight w v).apply_symm_apply z⟩
    apply (changeWeight_mem_mixed hA ho hb hc hn w v _).mp
    rw [(changeWeight w v).apply_symm_apply]
    exact hz

def changeMixedWeight : mixedSpace hA ho hb hc hn w ≃ₗ[ℝ] mixedSpace hA ho hb hc hn v :=
  (changeWeight w v).toLinearEquiv.ofSubmodules _ _ (changeWeight_map_mixed hA ho hb hc hn w v)

theorem changeMixedWeight_apply (u : mixedSpace hA ho hb hc hn w) :
    (changeMixedWeight hA ho hb hc hn w v u).val = changeWeight w v u.val := rfl

theorem mixedValue_nonneg (i : ℕ) : 0 ≤ mixedValue hA ho hb hc hn w i :=
  (mixed_ground_positive hA ho hb hc hn w).le.trans
    (mixedValue_monotone hA ho hb hc hn w (Nat.zero_le i))

theorem changeMixedWeight_energy_lower (m : ℝ)
    (hlo : ∀ᵐ z ∂volume.restrict (domain A B), m * (w.density z : ℝ) ≤ (v.density z : ℝ))
    (u : mixedSpace hA ho hb hc hn w) :
    m * Variational.energy (mixedInclusion hA ho hb hc hn w) u u ≤
      Variational.energy (mixedInclusion hA ho hb hc hn v)
        (changeMixedWeight hA ho hb hc hn w v u) (changeMixedWeight hA ho hb hc hn w v u) := by
  calc
    _ = m * energy w u.val u.val := congrArg (fun r : ℝ => m * r)
      (mixed_variational_energy hA ho hb hc hn w u u)
    _ ≤ energy v (changeWeight w v u.val) (changeWeight w v u.val) :=
      changeWeight_energy_lower w v m hlo u.val
    _ = _ := (mixed_variational_energy hA ho hb hc hn v
      (changeMixedWeight hA ho hb hc hn w v u) (changeMixedWeight hA ho hb hc hn w v u)).symm

theorem changeMixedWeight_energy_upper (M : ℝ)
    (hhi : ∀ᵐ z ∂volume.restrict (domain A B), (v.density z : ℝ) ≤ M * (w.density z : ℝ))
    (u : mixedSpace hA ho hb hc hn w) :
    Variational.energy (mixedInclusion hA ho hb hc hn v)
      (changeMixedWeight hA ho hb hc hn w v u) (changeMixedWeight hA ho hb hc hn w v u) ≤
      M * Variational.energy (mixedInclusion hA ho hb hc hn w) u u := by
  calc
    _ = energy v (changeWeight w v u.val) (changeWeight w v u.val) :=
      mixed_variational_energy hA ho hb hc hn v
        (changeMixedWeight hA ho hb hc hn w v u) (changeMixedWeight hA ho hb hc hn w v u)
    _ ≤ M * energy w u.val u.val := changeWeight_energy_upper w v M hhi u.val
    _ = _ := congrArg (fun r : ℝ => M * r) (mixed_variational_energy hA ho hb hc hn w u u).symm

theorem mixed_weight_compare {m M : ℝ} (hm : 0 < m) (hM : 0 < M)
    (hlo : ∀ᵐ z ∂volume.restrict (domain A B), m * (w.density z : ℝ) ≤ (v.density z : ℝ))
    (hhi : ∀ᵐ z ∂volume.restrict (domain A B), (v.density z : ℝ) ≤ M * (w.density z : ℝ)) (i : ℕ) :
    (m / M) * mixedValue hA ho hb hc hn w i ≤ mixedValue hA ho hb hc hn v i ∧
      mixedValue hA ho hb hc hn v i ≤ (M / m) * mixedValue hA ho hb hc hn w i := by
  unfold mixedValue
  apply Variational.formValue_compare (V := mixedSpace hA ho hb hc hn w) (H := ScalarL2 w)
    (V' := mixedSpace hA ho hb hc hn v) (H' := ScalarL2 v)
    (T := changeMixedWeight hA ho hb hc hn w v) (hm := hm) (hM := hM)
  · exact mixed_inclusion_injective hA ho hb hc hn w
  · exact mixed_inclusion_injective hA ho hb hc hn v
  · exact mixedValue_nonneg hA ho hb hc hn w
  · exact mixedValue_nonneg hA ho hb hc hn v
  · intro u
    exact changeWeight_scalar_lower w v m hlo u.val
  · intro u
    exact changeWeight_scalar_upper w v M hhi u.val
  · exact changeMixedWeight_energy_lower hA ho hb hc hn w v m hlo
  · exact changeMixedWeight_energy_upper hA ho hb hc hn w v M hhi

end HotSpots.Cylinder
