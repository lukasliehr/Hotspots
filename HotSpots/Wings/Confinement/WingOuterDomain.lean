import HotSpots.Wings.Confinement.WingMassTraces

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Metric

namespace HotSpots.Wing
open Cylinder

def outerDomain (n : ℕ) (m : ℝ) : Set (Space (n + 1)) :=
  domain n m \ closure (CorePotential.core n)

theorem outerDomain_eq {n : ℕ} {m : ℝ} (hm : 0 < m) :
    outerDomain n m = leftDomain n m ∪ rightDomain n m := by
  ext z
  constructor
  · rintro ⟨hz, hnot⟩
    by_cases hl : (coordinate n z).1 < -4
    · exact Or.inl ⟨⟨hz.1.1, hl⟩, hz.2⟩
    · have hr : 4 < (coordinate n z).1 := by
        by_contra hr
        have hcl := slab_point_mem_closure (by norm_num : (-4 : ℝ) < 4)
          ⟨le_of_not_gt hl, le_of_not_gt hr⟩ (subset_closure hz.2)
        apply hnot
        change z ∈ closure (slab (-4) 4 (ball (0 : Space n) (2 * Real.sqrt n)))
        convert hcl using 1
        exact (point_coordinate n z).symm
      exact Or.inr ⟨⟨hr, hz.1.2⟩, hz.2⟩
  · rintro (hl | hr)
    · refine ⟨left_subset_domain hm hl, ?_⟩
      intro hcore
      have h := closure_slab_coordinates n (-4) 4 (2 * Real.sqrt n) hcore
      linarith [hl.1.2, h.1.1]
    · refine ⟨right_subset_domain hm hr, ?_⟩
      intro hcore
      have h := closure_slab_coordinates n (-4) 4 (2 * Real.sqrt n) hcore
      linarith [hr.1.1, h.1.2]

theorem wings_disjoint (n : ℕ) (m : ℝ) : Disjoint (leftDomain n m) (rightDomain n m) := by
  apply Set.disjoint_left.mpr
  intro z hl hr
  linarith [hl.1.2, hr.1.1]

theorem outerDomain_integral {n : ℕ} {m : ℝ} (hm : 0 < m) {f : Space (n + 1) → ℝ}
    (hf : IntegrableOn f (domain n m)) :
    (∫ z in outerDomain n m, f z) = (∫ z in leftDomain n m, f z) + ∫ z in rightDomain n m, f z := by
  rw [outerDomain_eq hm]
  exact setIntegral_union (wings_disjoint n m) (slab_open isOpen_ball).measurableSet
    (hf.mono_set (left_subset_domain hm)) (hf.mono_set (right_subset_domain hm))

end HotSpots.Wing
