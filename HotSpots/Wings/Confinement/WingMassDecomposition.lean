import HotSpots.Wings.Confinement.WingDensity

/-! The exact core-plus-wings mass identity, including the null attaching interfaces. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter Metric

namespace HotSpots.Wing

variable {n : ℕ}

def rightDomain (n : ℕ) (m : ℝ) : Set (Space (n + 1)) :=
  Cylinder.slab 4 (4 + length m) (ball 0 (2 * Real.sqrt n))

def leftDomain (n : ℕ) (m : ℝ) : Set (Space (n + 1)) :=
  Cylinder.slab (-4 - length m) (-4) (ball 0 (2 * Real.sqrt n))

theorem right_subset_domain {m : ℝ} (hm : 0 < m) : rightDomain n m ⊆ domain n m :=
  Cylinder.slab_mono (by linarith [length_pos hm]) le_rfl

theorem left_subset_domain {m : ℝ} (hm : 0 < m) : leftDomain n m ⊆ domain n m :=
  Cylinder.slab_mono le_rfl (by linarith [length_pos hm])

theorem integral_domain_split {m : ℝ} (hm : 0 < m) {f : Space (n + 1) → ℝ}
    (hf : IntegrableOn f (domain n m)) :
    (∫ z in domain n m, f z) = (∫ z in leftDomain n m, f z) +
      (∫ z in CorePotential.core n, f z) + ∫ z in rightDomain n m, f z := by
  have hmids : Cylinder.slab (-4) (4 + length m) (ball (0 : Space n) (2 * Real.sqrt n)) ⊆ domain n m :=
    Cylinder.slab_mono (by linarith [length_pos hm]) le_rfl
  have h₁ := Cylinder.slab_integral_split (a := -4 - length m) (c := -4) (b := 4 + length m)
    (B := ball (0 : Space n) (2 * Real.sqrt n)) (by linarith [length_pos hm]) (by linarith [length_pos hm])
    (hf.mono_set (left_subset_domain hm)) (hf.mono_set hmids)
  have h₂ := Cylinder.slab_integral_split (a := (-4 : ℝ)) (c := 4) (b := 4 + length m)
    (B := ball (0 : Space n) (2 * Real.sqrt n)) (by norm_num) (by linarith [length_pos hm])
    (hf.mono_set (core_subset_domain hm)) (hf.mono_set (right_subset_domain hm))
  exact h₁.trans ((congrArg (fun r => (∫ z in leftDomain n m, f z) + r) h₂).trans (add_assoc _ _ _).symm)

def rightMass (E : Space (n + 1) → ℝ) (c m ell : ℝ) : ℝ := ∫ z in rightDomain n m, density E c m ell z

def leftMass (E : Space (n + 1) → ℝ) (c m ell : ℝ) : ℝ := ∫ z in leftDomain n m, density E c m ell z

theorem rightMass_nonneg (E : Space (n + 1) → ℝ) (c m ell : ℝ) : 0 ≤ rightMass E c m ell :=
  integral_nonneg (fun z => (density_pos E c m ell z).le)

theorem density_even {E : Space (n + 1) → ℝ} (he : ∀ z, E (Cylinder.reflection n z) = E z)
    (c m ell : ℝ) (z : Space (n + 1)) : density E c m ell (Cylinder.reflection n z) = density E c m ell z := by
  rw [density, potential_even he c m ell z]
  rfl

theorem leftMass_eq_right {E : Space (n + 1) → ℝ} (he : ∀ z, E (Cylinder.reflection n z) = E z)
    (c m ell : ℝ) : leftMass E c m ell = rightMass E c m ell := by
  have h := (Cylinder.reflection_slab_preserving (4 : ℝ) (4 + length m)
    (ball (0 : Space n) (2 * Real.sqrt n))).integral_comp (Cylinder.reflection n).toHomeomorph.measurableEmbedding
    (density E c m ell)
  have hf : (fun z => density E c m ell (Cylinder.reflection n z)) = density E c m ell :=
    funext (density_even he c m ell)
  rw [hf] at h
  simpa only [leftMass, rightMass, leftDomain, rightDomain, neg_add, sub_eq_add_neg] using h

theorem normalization_sub_core_eq_twice {E : Space (n + 1) → ℝ}
    (he : ∀ z, E (Cylinder.reflection n z) = E z)
    (hP : ∀ z ∈ CorePotential.core n, 0 ≤ E z) {c m ell : ℝ} (hm : 0 < m)
    (hf : IntegrableOn (density E c m ell) (domain n m)) :
    normalization E c m ell - coreNormalization E = 2 * rightMass E c m ell := by
  have hcore : (∫ z in CorePotential.core n, density E c m ell z) = coreNormalization E := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) (s := CorePotential.core n)
      (Cylinder.slab_open isOpen_ball).measurableSet] with z hz
    exact density_core c m ell (subset_closure hz) (hP z hz)
  have h := integral_domain_split hm hf
  change normalization E c m ell = leftMass E c m ell + _ + rightMass E c m ell at h
  rw [hcore, leftMass_eq_right he] at h
  linarith

end HotSpots.Wing
