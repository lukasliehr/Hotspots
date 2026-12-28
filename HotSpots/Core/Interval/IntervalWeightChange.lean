import HotSpots.Core.Interval.IntervalSpectrum
import HotSpots.Core.Interval.WeightedGraphChange
import HotSpots.Core.Interval.FormSpectralComparison

/-! Changing a bounded positive interval weight preserves the actual mixed
trace kernel and compares all ordered eigenvalues, including the Neumann zero. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.Interval

open WeightedSobolev

theorem changeWeight_mem_mixed {A : ℝ} (hA : 0 < A) (w v : Weight (domain A)) (u : graph w) :
    changeWeight w v u ∈ mixedSpace hA v ↔ u ∈ mixedSpace hA w := by
  rw [mem_mixedSpace, mem_mixedSpace]
  change leftTrace hA (toBaseGraph v (changeWeight w v u)) = 0 ↔
    leftTrace hA (toBaseGraph w u) = 0
  rw [changeWeight_toBase]

theorem changeWeight_map_mixed {A : ℝ} (hA : 0 < A) (w v : Weight (domain A)) :
    (mixedSpace hA w).map (changeWeight w v).toLinearMap = mixedSpace hA v := by
  ext z
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact (changeWeight_mem_mixed hA w v u).mpr hu
  · intro hz
    refine ⟨(changeWeight w v).symm z, ?_, (changeWeight w v).apply_symm_apply z⟩
    apply (changeWeight_mem_mixed hA w v _).mp
    rw [(changeWeight w v).apply_symm_apply]
    exact hz

def changeMixedWeight {A : ℝ} (hA : 0 < A) (w v : Weight (domain A)) :
    mixedSpace hA w ≃ₗ[ℝ] mixedSpace hA v :=
  (changeWeight w v).toLinearEquiv.ofSubmodules _ _ (changeWeight_map_mixed hA w v)

theorem changeMixedWeight_apply {A : ℝ} (hA : 0 < A) (w v : Weight (domain A))
    (u : mixedSpace hA w) : (changeMixedWeight hA w v u).val = changeWeight w v u.val := rfl

theorem mixedInclusion_norm_le_one {A : ℝ} (hA : 0 < A) (w : Weight (domain A)) :
    ‖mixedInclusion hA w‖ ≤ 1 := by
  unfold mixedInclusion
  exact subspaceScalarMap_norm_le_one w (mixedSpace hA w)

theorem mixedInclusion_injective {A : ℝ} (hA : 0 < A) (w : Weight (domain A)) :
    Function.Injective (mixedInclusion hA w) :=
  subspaceScalarMap_injective w (mixedSpace hA w) (domain_open A)

theorem mixedValue_nonneg {A : ℝ} (hA : 0 < A) (w : Weight (domain A)) (n : ℕ) :
    0 ≤ mixedValue hA w n := by
  unfold mixedValue
  apply Variational.formValue_nonneg
  exact mixedInclusion_norm_le_one hA w

theorem mixedInclusion_energy {A : ℝ} (hA : 0 < A) (w : Weight (domain A))
    (u z : mixedSpace hA w) :
    Variational.energy (mixedInclusion hA w) u z = energy w u.val z.val :=
  subspace_variational_energy w (mixedSpace hA w) u z

theorem changeMixedWeight_energy_lower {A : ℝ} (hA : 0 < A) (w v : Weight (domain A)) (m : ℝ)
    (hlo : ∀ᵐ x ∂volume.restrict (domain A), m * (w.density x : ℝ) ≤ (v.density x : ℝ))
    (u : mixedSpace hA w) :
    m * Variational.energy (mixedInclusion hA w) u u ≤
      Variational.energy (mixedInclusion hA v) (changeMixedWeight hA w v u) (changeMixedWeight hA w v u) := by
  calc
    m * Variational.energy (mixedInclusion hA w) u u = m * energy w u.val u.val :=
      congrArg (fun z : ℝ => m * z) (mixedInclusion_energy hA w u u)
    _ ≤ energy v (changeWeight w v u.val) (changeWeight w v u.val) :=
      changeWeight_energy_lower w v m hlo u.val
    _ = Variational.energy (mixedInclusion hA v)
        (changeMixedWeight hA w v u) (changeMixedWeight hA w v u) :=
      (mixedInclusion_energy hA v (changeMixedWeight hA w v u) (changeMixedWeight hA w v u)).symm

theorem changeMixedWeight_energy_upper {A : ℝ} (hA : 0 < A) (w v : Weight (domain A)) (M : ℝ)
    (hhi : ∀ᵐ x ∂volume.restrict (domain A), (v.density x : ℝ) ≤ M * (w.density x : ℝ))
    (u : mixedSpace hA w) :
    Variational.energy (mixedInclusion hA v) (changeMixedWeight hA w v u) (changeMixedWeight hA w v u) ≤
      M * Variational.energy (mixedInclusion hA w) u u := by
  calc
    Variational.energy (mixedInclusion hA v) (changeMixedWeight hA w v u) (changeMixedWeight hA w v u) =
        energy v (changeWeight w v u.val) (changeWeight w v u.val) :=
      mixedInclusion_energy hA v (changeMixedWeight hA w v u) (changeMixedWeight hA w v u)
    _ ≤ M * energy w u.val u.val := changeWeight_energy_upper w v M hhi u.val
    _ = M * Variational.energy (mixedInclusion hA w) u u :=
      congrArg (fun z : ℝ => M * z) (mixedInclusion_energy hA w u u).symm

theorem mixed_weight_compare {A : ℝ} (hA : 0 < A) (w v : Weight (domain A))
    {m M : ℝ} (hm : 0 < m) (hM : 0 < M)
    (hlo : ∀ᵐ x ∂volume.restrict (domain A), m * (w.density x : ℝ) ≤ (v.density x : ℝ))
    (hhi : ∀ᵐ x ∂volume.restrict (domain A), (v.density x : ℝ) ≤ M * (w.density x : ℝ))
    (n : ℕ) :
    (m / M) * mixedValue hA w n ≤ mixedValue hA v n ∧
      mixedValue hA v n ≤ (M / m) * mixedValue hA w n := by
  unfold mixedValue
  apply Variational.formValue_compare (V := mixedSpace hA w) (H := ScalarL2 w)
    (V' := mixedSpace hA v) (H' := ScalarL2 v)
    (T := changeMixedWeight hA w v) (hm := hm) (hM := hM)
  · exact mixedInclusion_injective hA w
  · exact mixedInclusion_injective hA v
  · intro i
    change 0 ≤ mixedValue hA w i
    exact mixedValue_nonneg hA w i
  · intro i
    change 0 ≤ mixedValue hA v i
    exact mixedValue_nonneg hA v i
  · intro u
    exact changeWeight_scalar_lower w v m hlo u.val
  · intro u
    exact changeWeight_scalar_upper w v M hhi u.val
  · exact changeMixedWeight_energy_lower hA w v m hlo
  · exact changeMixedWeight_energy_upper hA w v M hhi

theorem neumann_weight_compare {A : ℝ} (hA : 0 < A) (w v : Weight (domain A))
    {m M : ℝ} (hm : 0 < m) (hM : 0 < M)
    (hlo : ∀ᵐ x ∂volume.restrict (domain A), m * (w.density x : ℝ) ≤ (v.density x : ℝ))
    (hhi : ∀ᵐ x ∂volume.restrict (domain A), (v.density x : ℝ) ≤ M * (w.density x : ℝ))
    (n : ℕ) :
    (m / M) * Variational.formValue (scalarMap w) (neumannSpectrum hA w) n ≤
        Variational.formValue (scalarMap v) (neumannSpectrum hA v) n ∧
      Variational.formValue (scalarMap v) (neumannSpectrum hA v) n ≤
        (M / m) * Variational.formValue (scalarMap w) (neumannSpectrum hA w) n := by
  refine Variational.formValue_compare (scalarMap w) (scalarMap v)
    (neumannSpectrum hA w) (neumannSpectrum hA v)
    (scalarMap_injective w (domain_open A)) (scalarMap_injective v (domain_open A))
    (Variational.formValue_nonneg (scalarMap w) (neumannSpectrum hA w) (scalarMap_norm_le_one w))
    (Variational.formValue_nonneg (scalarMap v) (neumannSpectrum hA v) (scalarMap_norm_le_one v))
    (changeWeight w v).toLinearEquiv hm hM ?_ ?_ ?_ ?_ n
  · exact changeWeight_scalar_lower w v m hlo
  · exact changeWeight_scalar_upper w v M hhi
  · intro u
    change m * Variational.energy (scalarMap w) u u ≤
      Variational.energy (scalarMap v) (changeWeight w v u) (changeWeight w v u)
    rw [variational_energy w u u, variational_energy v (changeWeight w v u) (changeWeight w v u)]
    exact changeWeight_energy_lower w v m hlo u
  · intro u
    change Variational.energy (scalarMap v) (changeWeight w v u) (changeWeight w v u) ≤
      M * Variational.energy (scalarMap w) u u
    rw [variational_energy w u u, variational_energy v (changeWeight w v u) (changeWeight w v u)]
    exact changeWeight_energy_upper w v M hhi u

end HotSpots.Interval
