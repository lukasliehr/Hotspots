import HotSpots.Regularity.Extension.MixedDerivativeBound

/-! The elementary mixed-derivative estimate is controlled by the actual
finite weak-array norm, for every ordinary derivative of admissible order. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ContDiff

namespace HotSpots.Sobolev.Test
variable {d : ℕ} {D : Set (Space d)}

theorem iterateDirections_append (φ : Sobolev.Test D) (w z : List (Fin d)) :
    φ.iterateDirections (w ++ z) = (φ.iterateDirections w).iterateDirections z := by
  exact List.foldl_append

end HotSpots.Sobolev.Test

namespace HotSpots.SmoothWeakArray
variable {d m : ℕ} {K : Set (Space d)}

def wordOfList (w : List (Fin d)) (hw : w.length ≤ m) : WeakArray.Word d m :=
  ⟨⟨w.length, by omega⟩, w.get⟩

theorem component_wordOfList (φ : Test d) (w : List (Fin d)) (hw : w.length ≤ m) :
    component φ (wordOfList w hw) = φ.iterateDirections w := by
  simp only [component, wordOfList, List.ofFn_get]

theorem iterated_norm_le (hK : IsCompact K) (φ : Test d) (hs : tsupport φ ⊆ K)
    (w : List (Fin d)) (hw : w.length + d ≤ m) (x : Space d) :
    ‖φ.iterateDirections w x‖ ≤ Real.sqrt ((volume.restrict K).real univ) * ‖onArray univ m φ‖ := by
  let z := w ++ List.ofFn (id : Fin d → Fin d)
  have hz : z.length ≤ m := by simpa only [z, List.length_append, List.length_ofFn] using hw
  have he : scalar univ (CoordinateFTC.mixed (φ.iterateDirections w)) =
      (onArray univ m φ).val (wordOfList z hz) := by
    change scalar univ _ = scalar univ (component φ (wordOfList z hz))
    rw [component_wordOfList]
    simp only [z, Sobolev.Test.iterateDirections_append, CoordinateFTC.mixed]
  have hnorm : ‖scalar univ (CoordinateFTC.mixed (φ.iterateDirections w))‖ ≤ ‖onArray univ m φ‖ := by
    rw [he]
    exact PiLp.norm_apply_le (onArray univ m φ).val (wordOfList z hz)
  exact (CoordinateFTC.compact_mixed_l2_bound hK (φ.iterateDirections w)
    ((φ.iterateDirections_tsupport w).trans hs) x).trans
      (mul_le_mul_of_nonneg_left hnorm (Real.sqrt_nonneg _))

theorem norm_le (hK : IsCompact K) (φ : Test d) (hs : tsupport φ ⊆ K) (hm : d ≤ m) (x : Space d) :
    ‖φ x‖ ≤ Real.sqrt ((volume.restrict K).real univ) * ‖onArray univ m φ‖ := by
  simpa only [Sobolev.Test.iterateDirections_nil] using iterated_norm_le hK φ hs [] (by simpa using hm) x

end HotSpots.SmoothWeakArray
