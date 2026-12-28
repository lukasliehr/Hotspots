import HotSpots.Regularity.Extension.ChartLocalExtension
import HotSpots.Regularity.Extension.FiniteSmoothPartition
import HotSpots.Regularity.Extension.CompactOperatorCk
import HotSpots.Ratio.Basic

/-! Finite chart extensions are localized by an actual smooth partition and
summed as bounded linear maps on the finite family of local Sobolev arrays. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000
open MeasureTheory Set Filter
open scoped ContDiff

namespace HotSpots.WeakArray
variable {d m : ℕ} {ι : Type*} [Fintype ι]

abbrev ChartArrays (U : ι → Set (Space d)) (m : ℕ) := PiLp 2 (fun i => graph (U i) m)

def chartAssembly {U S : ι → Set (Space d)} {T : ι → SmoothVolumeChart d}
    (E : ∀ i, ChartExtensionData (U i) (S i) m (T i)) (φ : ι → SmoothWeakArray.Test d) :
    ChartArrays U m →L[ℝ] graph (univ : Set (Space d)) m :=
  ∑ i, (SmoothCutoff.arrayMap isOpen_univ (φ i)).comp
    ((E i).operator.comp (PiLp.proj (𝕜 := ℝ) 2 (fun i => graph (U i) m) i))

theorem chartAssembly_ae {U S : ι → Set (Space d)} {T : ι → SmoothVolumeChart d}
    (E : ∀ i, ChartExtensionData (U i) (S i) m (T i)) (φ : ι → SmoothWeakArray.Test d)
    (u : ChartArrays U m) :
    scalarMap univ m (chartAssembly E φ u) =ᵐ[volume.restrict univ]
      fun x => ∑ i, φ i x * scalarMap univ m ((E i).operator (u i)) x := by
  have he : scalarMap univ m (chartAssembly E φ u) =
      ∑ i, SmoothCutoff.multiply univ (φ i) (scalarMap univ m ((E i).operator (u i))) := by
    simp only [chartAssembly, ContinuousLinearMap.sum_apply, ContinuousLinearMap.comp_apply,
      map_sum, PiLp.proj_apply, SmoothCutoff.arrayMap_scalar]
  rw [he]
  filter_upwards [l2_sum_ae Finset.univ (fun i => SmoothCutoff.multiply univ (φ i)
      (scalarMap univ m ((E i).operator (u i)))),
    Filter.eventually_all.mpr (fun i => SmoothCutoff.multiply_ae (φ i)
      (scalarMap univ m ((E i).operator (u i))))] with x hx hmul
  rw [hx]
  exact Finset.sum_congr rfl (fun i _ => hmul i)

theorem chartAssembly_supported {U S : ι → Set (Space d)} {T : ι → SmoothVolumeChart d}
    (E : ∀ i, ChartExtensionData (U i) (S i) m (T i)) (φ : ι → SmoothWeakArray.Test d)
    (u : ChartArrays U m) :
    ∀ᵐ x ∂volume.restrict univ, x ∉ ⋃ i, tsupport (φ i) →
      scalarMap univ m (chartAssembly E φ u) x = 0 := by
  filter_upwards [chartAssembly_ae E φ u] with x hx
  intro hn
  rw [hx]
  apply Finset.sum_eq_zero
  intro i _
  rw [image_eq_zero_of_notMem_tsupport (fun hi => hn (mem_iUnion_of_mem i hi)), zero_mul]

theorem chartAssembly_agreement {D : Set (Space d)} (hD : IsOpen D)
    {U S V : ι → Set (Space d)} {T : ι → SmoothVolumeChart d}
    (E : ∀ i, ChartExtensionData (U i) (S i) m (T i))
    (hV : ∀ i, IsOpen (V i))
    (hpatch : ∀ i, D ∩ V i ⊆ (T i).homeomorph.symm ⁻¹' S i)
    (φ : ι → SmoothWeakArray.Test d) (hφ : ∀ i, tsupport (φ i) ⊆ V i)
    (hone : ∀ x ∈ D, ∑ i, φ i x = 1)
    (u : ChartArrays U m) {f : Space d → ℝ}
    (hf : ∀ i, (fun x => scalarMap (U i) m (u i) ((T i).homeomorph.symm x))
      =ᵐ[volume.restrict (D ∩ V i)] f) :
    scalarMap univ m (chartAssembly E φ u) =ᵐ[volume.restrict D] f := by
  have he (i : ι) : ∀ᵐ x ∂volume.restrict D, x ∈ V i →
      scalarMap univ m ((E i).operator (u i)) x = f x := by
    have hi : scalarMap univ m ((E i).operator (u i)) =ᵐ[volume.restrict (D ∩ V i)] f := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (hpatch i) ((E i).agreement (u i)), hf i]
        with x h₁ h₂
      exact h₁.trans h₂
    apply (ae_restrict_iff' (hV i).measurableSet).mp
    simpa only [Measure.restrict_restrict (hV i).measurableSet, inter_comm] using! hi
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (subset_univ D) (chartAssembly_ae E φ u),
    Filter.eventually_all.mpr he, ae_restrict_mem hD.measurableSet] with x hx hg hxD
  rw [hx]
  calc
    ∑ i, φ i x * scalarMap univ m ((E i).operator (u i)) x = ∑ i, φ i x * f x := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hm : x ∈ tsupport (φ i)
      · rw [hg i (hφ i hm)]
      · rw [image_eq_zero_of_notMem_tsupport hm, zero_mul, zero_mul]
    _ = (∑ i, φ i x) * f x := (Finset.sum_mul _ _ _).symm
    _ = f x := by rw [hone x hxD, one_mul]

theorem chartAssembly_ck {k : ℕ} {U S : ι → Set (Space d)} {T : ι → SmoothVolumeChart d}
    (E : ∀ i, ChartExtensionData (U i) (S i) (d + k) (T i))
    (φ : ι → SmoothWeakArray.Test d) : Nonempty (CkRealization (X := ChartArrays U (d + k)) (d := d) (k := k) (chartAssembly E φ)) := by
  apply compact_operator_ck (X := ChartArrays U (d + k)) (chartAssembly E φ)
    (isCompact_iUnion (fun i => (φ i).compact))
  exact chartAssembly_supported E φ

end HotSpots.WeakArray
