import HotSpots.Regularity.Extension.CoordinateFTC

/-! Repeating the scalar fundamental theorem over distinct coordinates and
using Tonelli gives the full mixed-derivative L1 bound. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal ContDiff

namespace HotSpots.CoordinateFTC
variable {d : ℕ}

theorem iterated_bound (w : List (Fin d)) (hw : w.Nodup) (φ : SmoothWeakArray.Test d) (x : Fin d → ℝ) :
    ‖piFun φ x‖ₑ ≤ lmarginal (fun _ : Fin d => (volume : Measure ℝ)) w.toFinset
      (fun y => ‖piFun (φ.iterateDirections w) y‖ₑ) x := by
  induction w generalizing φ x with
  | nil => simp [Sobolev.Test.iterateDirections_nil]
  | cons i w ih =>
    have hn : i ∉ w.toFinset := by simpa only [List.mem_toFinset] using (List.nodup_cons.mp hw).1
    rw [List.toFinset_cons, lmarginal_insert _ ((piFun_contDiff (φ.iterateDirections (i :: w))).continuous.measurable.enorm) hn]
    apply (coordinate_bound φ x i).trans
    apply lintegral_mono
    intro s
    exact ih (List.nodup_cons.mp hw).2 (φ.direction (EuclideanSpace.single i 1)) (Function.update x i s)

theorem full_mixed_bound (φ : SmoothWeakArray.Test d) (x : Space d) :
    ‖φ x‖ₑ ≤ ∫⁻ y : Space d, ‖φ.iterateDirections (List.ofFn (id : Fin d → Fin d)) y‖ₑ := by
  let w := List.ofFn (id : Fin d → Fin d)
  have hw : w.Nodup := List.nodup_ofFn.mpr Function.injective_id
  have hfull : w.toFinset = Finset.univ := by
    ext i
    simp [w]
  have h := iterated_bound w hw φ x.ofLp
  rw [hfull, lmarginal_univ] at h
  change ‖φ x‖ₑ ≤ _ at h
  have hi := (PiLp.volume_preserving_toLp (Fin d)).lintegral_comp
    (show Measurable (fun y : Space d => ‖φ.iterateDirections w y‖ₑ) from
      (φ.iterateDirections w).smooth.continuous.measurable.enorm)
  exact h.trans_eq hi

end HotSpots.CoordinateFTC
