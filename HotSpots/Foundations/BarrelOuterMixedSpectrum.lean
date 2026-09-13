import HotSpots.Foundations.BarrelOuterMixedGap
import HotSpots.Foundations.FormGroundState
import HotSpots.Foundations.LowestSubspaceSimplicity
import HotSpots.Foundations.FormHeat

/-! Compact spectral realization of the actual outer mixed form, including
attainment, a positive ground state, and simplicity. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace HotSpots.Barrel
open WeightedSobolev

variable {k p : ℕ} [NeZero p] (hp : 0 < p) {D : Set (Space k)} (W : BaseWeight D)
  (ho : IsOpen D) {R : Space k → ℝ} (hR : ContinuousOn R (closure D))
  (hD : IsBoundedConvexDomain D) (hconc : ConcaveOn ℝ (closure D) R)
  (hpositive : ∀ x ∈ closure D, 0 < R x)
  [IsProbabilityMeasure (weightedVolume p D R W.ennDensity)]
  {C : ℝ≥0} (hbound : ∀ x ∈ D, R x ≤ C)

local notation "WV" => W.onBarrel p ho hR
local notation "S" => outerMixedSpace hp W ho hR hD hconc hpositive hbound
local notation "J" => outerMixedInclusion hp W ho hR hD hconc hpositive hbound
local notation "oK" => domain_open p ho hR
local notation "bK" => domain_bounded p (And.left (And.right (And.right hD))) hR
local notation "cK" => domain_convex p (And.right (And.right (And.right hD))) hconc
local notation "nK" => domain_nonempty p (And.left hD) hpositive

def outerMixedSpectrum : CompactSpectrum.OrderedData
    (Variational.resolvent (V := S) (H := ScalarL2 WV) J) := by
  apply Variational.compactSpectrum (V := S) (H := ScalarL2 WV) J
  · exact outerMixed_inclusion_dense hp W ho hR hD hconc hpositive hbound
  · exact outerMixed_inclusion_compact hp W ho hR hD hconc hpositive hbound
  · exact scalarL2_not_finiteDimensional WV (by omega : 0 < k + p) oK bK nK

local notation "spec" => outerMixedSpectrum hp W ho hR hD hconc hpositive hbound

def outerMixedValue (j : ℕ) : ℝ :=
  Variational.formValue (V := S) (H := ScalarL2 WV) J spec j

def outerMixedVector (j : ℕ) : S :=
  Variational.formVector (V := S) (H := ScalarL2 WV) J spec j

local notation "val" => outerMixedValue hp W ho hR hD hconc hpositive hbound
local notation "vec" => outerMixedVector hp W ho hR hD hconc hpositive hbound

theorem outerMixedVector_eigen (j : ℕ) :
    Variational.IsEigenfunction (V := S) (H := ScalarL2 WV) J (val j) (vec j) :=
  Variational.formVector_eigen (V := S) (H := ScalarL2 WV) _ _ _

theorem outerMixedVector_scalar (j : ℕ) : J (vec j) = (spec).basis j :=
  Variational.formVector_scalar (V := S) (H := ScalarL2 WV) _ _ _

theorem outerMixed_ground_lower_bound (u : S) :
    val 0 * ‖scalarMap WV u.val‖ ^ 2 ≤ energy WV u.val u.val := by
  have h := Variational.energy_ge_ground (V := S) (H := ScalarL2 WV) J spec
    (outerMixed_inclusion_injective hp W ho hR hD hconc hpositive hbound) u
  change val 0 * ‖scalarMap WV u.val‖ ^ 2 ≤ Variational.energy J u u at h
  rwa [outerMixed_variational_energy hp W ho hR hD hconc hpositive hbound u u] at h

theorem outerMixedValue_gap (j : ℕ) :
    (p : ℝ) ^ 2 / (4 * (C : ℝ) ^ 2) ≤ val j := by
  have he := outerMixedVector_eigen hp W ho hR hD hconc hpositive hbound j
  have hs : 0 < ‖J (vec j)‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr he.1)
  have hi := outerMixed_gap hp W ho hR hD hconc hpositive hbound (vec j)
  have henergy : energy WV (vec j).val (vec j).val = val j * ‖J (vec j)‖ ^ 2 := by
    exact (outerMixed_variational_energy hp W ho hR hD hconc hpositive hbound
      (vec j) (vec j)).symm.trans
        ((he.2 (vec j)).trans (congrArg (fun t : ℝ => val j * t)
          (real_inner_self_eq_norm_sq (J (vec j)))))
  exact (mul_le_mul_iff_left₀ hs).mp (hi.trans_eq henergy)

theorem outerMixed_ground_positive : 0 < val 0 := by
  obtain ⟨x, hx⟩ := hD.1
  have hC : 0 < (C : ℝ) := (hpositive x (subset_closure hx)).trans_le (hbound x hx)
  have hpr : 0 < (p : ℝ) := by exact_mod_cast hp
  exact (by positivity : 0 < (p : ℝ) ^ 2 / (4 * (C : ℝ) ^ 2)).trans_le
    (outerMixedValue_gap hp W ho hR hD hconc hpositive hbound 0)

theorem outerMixed_attained_positive_simple :
    ∃ h : S, Variational.IsEigenfunction (V := S) (H := ScalarL2 WV) J (val 0) h ∧
      (∀ᵐ x ∂(WV).measure, 0 < scalarMap WV h.val x) ∧
      ∀ v : S, Variational.IsEigenfunction (V := S) (H := ScalarL2 WV) J (val 0) v →
        ∃ c : ℝ, v = c • h := by
  have hmin : ∀ v : S, val 0 * ‖subspaceScalarMap WV S v‖ ^ 2 ≤
      Variational.energy (V := S) (H := ScalarL2 WV) (subspaceScalarMap WV S) v v := by
    intro v
    rw [subspace_variational_energy]
    exact outerMixed_ground_lower_bound hp W ho hR hD hconc hpositive hbound v
  have he := outerMixedVector_eigen hp W ho hR hD hconc hpositive hbound 0
  have hatt : Variational.energy J (vec 0) (vec 0) = val 0 * ‖J (vec 0)‖ ^ 2 := by
    exact (he.2 (vec 0)).trans (congrArg (fun t : ℝ => val 0 * t)
      (real_inner_self_eq_norm_sq (J (vec 0))))
  exact (attained_lowest_simple WV oK bK cK nK S
    (outerMixedSpace_closed hp W ho hR hD hconc hpositive hbound)
    (fun f G hf hc hs => supported_weak_pair_mem_outerMixedSpace hp W ho hR hD hconc
      hpositive hbound hf hc hs)
    (negativePart_mem_outerMixedSpace hp W ho hR hD hconc hpositive hbound)
    hmin (vec 0) he.1 hatt).2

theorem outerMixedValue_monotone : Monotone val :=
  Variational.formValue_monotone (V := S) (H := ScalarL2 WV) _ _

theorem outerMixedValue_tendsto_atTop : Tendsto val atTop atTop :=
  Variational.formValue_tendsto_atTop (V := S) (H := ScalarL2 WV) _ _

theorem outerMixed_energy_series (u : S) :
    HasSum (fun j => val j * (inner ℝ (scalarMap WV u.val) ((spec).basis j)) ^ 2)
      (energy WV u.val u.val) := by
  have h := Variational.energy_series (V := S) (H := ScalarL2 WV) J spec
    (outerMixed_inclusion_injective hp W ho hR hD hconc hpositive hbound) u
  change HasSum (fun j => val j * (inner ℝ (scalarMap WV u.val) ((spec).basis j)) ^ 2)
    (Variational.energy J u u) at h
  rwa [outerMixed_variational_energy hp W ho hR hD hconc hpositive hbound u u] at h

theorem outerMixed_form_domain_iff (f : ScalarL2 WV) :
    f ∈ Set.range J ↔ Summable (fun j => (1 + val j) *
      (inner ℝ f ((spec).basis j)) ^ 2) :=
  Variational.form_domain_iff (V := S) (H := ScalarL2 WV) _ _
    (outerMixed_inclusion_injective hp W ho hR hD hconc hpositive hbound) f

end HotSpots.Barrel
