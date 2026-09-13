import HotSpots.Foundations.DirichletCoercivity
import HotSpots.Foundations.CompactSubspaceSpectrum
import HotSpots.Foundations.FormNonnegativeGround

/-! The constructed compact-test Dirichlet spectrum and an actual
nonnegative ground state. The coercive bound excludes zero energy. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
open MeasureTheory Set Filter
open scoped Topology

namespace HotSpots.Dirichlet
open WeightedSobolev
variable {d : ℕ} {D : Set (Space d)}
def inclusion (W : Weight D) : space (d := d) (D := D) W →L[ℝ] ScalarL2 (d := d) (K := D) W :=
  subspaceScalarMap W (space (d := d) (D := D) W)

theorem inclusion_energy (W : Weight D) (u v : space W) :
    Variational.energy (V := space W) (H := ScalarL2 W) (inclusion W) u v = energy W u.val v.val :=
  subspace_variational_energy W (space W) u v

variable (W : Weight D) (hd : 0 < d) (ho : IsOpen D) (hb : Bornology.IsBounded D)
  (hc : Convex ℝ D) (hn : D.Nonempty)

def spectrum : CompactSpectrum.OrderedData (H := ScalarL2 W)
    (Variational.resolvent (V := space W) (H := ScalarL2 W) (inclusion W)) := by
  apply Variational.compactSpectrum (V := space W) (H := ScalarL2 W) (inclusion W)
  · exact scalar_inclusion_dense (d := d) (D := D) W ho
  · exact scalar_inclusion_compact (d := d) (D := D) W ho hb hc
  · exact scalarL2_not_finiteDimensional (d := d) (K := D) W hd ho hb hn

def value (j : ℕ) : ℝ :=
  Variational.formValue (V := space (d := d) (D := D) W) (H := ScalarL2 (d := d) (K := D) W) (inclusion (d := d) (D := D) W) (spectrum W hd ho hb hc hn) j

def vector (j : ℕ) : space (d := d) (D := D) W :=
  Variational.formVector (V := space (d := d) (D := D) W) (H := ScalarL2 (d := d) (K := D) W) (inclusion (d := d) (D := D) W) (spectrum W hd ho hb hc hn) j

theorem vector_eigen (j : ℕ) :
    Variational.IsEigenfunction (V := space (d := d) (D := D) W) (H := ScalarL2 (d := d) (K := D) W) (inclusion (d := d) (D := D) W) (value W hd ho hb hc hn j)
      (vector W hd ho hb hc hn j) := Variational.formVector_eigen (V := space (d := d) (D := D) W) (H := ScalarL2 (d := d) (K := D) W) _ _ _

theorem vector_scalar (j : ℕ) :
    subspaceScalarMap W (space (d := d) (D := D) W) (vector W hd ho hb hc hn j) = (spectrum W hd ho hb hc hn).basis j :=
  Variational.formVector_scalar (V := space (d := d) (D := D) W) (H := ScalarL2 (d := d) (K := D) W) _ _ _

theorem ground_lower_bound (u : space (d := d) (D := D) W) :
    value W hd ho hb hc hn 0 * ‖scalarMap W u.val‖ ^ 2 ≤ energy W u.val u.val := by
  have h := Variational.energy_ge_ground (V := space (d := d) (D := D) W) (H := ScalarL2 (d := d) (K := D) W) (inclusion (d := d) (D := D) W)
    (spectrum W hd ho hb hc hn) (scalar_inclusion_injective W ho) u
  change value W hd ho hb hc hn 0 * ‖scalarMap W u.val‖ ^ 2 ≤
    Variational.energy (inclusion W) u u at h
  rwa [inclusion_energy] at h

theorem exists_nonnegative_ground :
    ∃ v : space (d := d) (D := D) W, Variational.IsEigenfunction (V := space (d := d) (D := D) W) (H := ScalarL2 (d := d) (K := D) W) (inclusion (d := d) (D := D) W)
      (value W hd ho hb hc hn 0) v ∧ ∀ᵐ x ∂W.measure, 0 ≤ scalarMap W v.val x := by
  let u := vector W hd ho hb hc hn 0
  let v : space (d := d) (D := D) W := ⟨absolute W ho hb hc hn u.val, absolute_mem_space (d := d) (D := D) W ho hb hc hn u.2⟩
  refine ⟨v, ?_, absolute_nonneg W ho hb hc hn u.val⟩
  apply Variational.eigenfunction_of_equal_energy_norm (V := space (d := d) (D := D) W) (H := ScalarL2 (d := d) (K := D) W) (inclusion (d := d) (D := D) W) _ u v
    (vector_eigen W hd ho hb hc hn 0)
  · exact Variational.energy_ge_ground (V := space (d := d) (D := D) W) (H := ScalarL2 (d := d) (K := D) W) (inclusion (d := d) (D := D) W)
      (spectrum W hd ho hb hc hn) (scalar_inclusion_injective W ho)
  · rw [inclusion_energy, inclusion_energy]
    exact absolute_energy W ho hb hc hn u.val
  · exact absolute_scalar_norm_sq W ho hb hc hn u.val

theorem exists_nonnegative_ground_positive_mean :
    ∃ v : space (d := d) (D := D) W, Variational.IsEigenfunction (V := space (d := d) (D := D) W) (H := ScalarL2 (d := d) (K := D) W) (inclusion (d := d) (D := D) W)
      (value W hd ho hb hc hn 0) v ∧
      (∀ᵐ x ∂W.measure, 0 ≤ scalarMap W v.val x) ∧ 0 < ∫ x, scalarMap W v.val x ∂W.measure := by
  letI : IsFiniteMeasure (volume.restrict D) := ⟨by simpa using hb.measure_lt_top (μ := volume)⟩
  obtain ⟨v, hv, hpos⟩ := exists_nonnegative_ground W hd ho hb hc hn
  refine ⟨v, hv, hpos, ?_⟩
  have hi : Integrable (scalarMap W v.val) W.measure := (Lp.memLp _).integrable (by norm_num)
  have hnonneg : 0 ≤ ∫ x, scalarMap W v.val x ∂W.measure := integral_nonneg_of_ae hpos
  by_contra! hnot
  have heq : (∫ x, scalarMap W v.val x ∂W.measure) = 0 := le_antisymm hnot hnonneg
  have hz := (integral_eq_zero_iff_of_nonneg_ae hpos hi).mp heq
  exact hv.1 (Lp.ext (hz.trans (Lp.coeFn_zero ℝ 2 W.measure).symm))

omit W in
theorem ordinary_ground_positive : 0 < value (OrdinaryNeumann.weight D) hd ho hb hc hn 0 := by
  let W := OrdinaryNeumann.weight D
  obtain ⟨M, hM⟩ := hb.exists_norm_le
  let R : ℝ := max M 0 + 1
  have hR : 0 < R := by dsimp [R]; linarith [le_max_right M 0]
  have hbox : ∀ x ∈ D, ∀ i : Fin d, |x i| ≤ R := by
    intro x hx i
    have hcoord : |x i| ≤ ‖x‖ := by
      simpa only [EuclideanSpace.inner_single_left, map_one, one_mul, norm_one,
        EuclideanSpace.norm_single] using abs_real_inner_le_norm (EuclideanSpace.single i 1) x
    exact hcoord.trans ((hM x hx).trans (by dsimp [R]; linarith [le_max_left M 0]))
  apply Variational.ground_positive_of_zero_excluded (V := space W) (H := ScalarL2 W)
    (inclusion W) (spectrum W hd ho hb hc hn)
  · exact subspaceScalarMap_norm_le_one (d := d) (K := D) W (space W)
  · intro u hu
    rw [inclusion_energy] at hu
    have he := eq_zero_of_zero_energy hd ho hb hR hbox u.2 hu
    change scalarMap W u.val = 0
    rw [he, map_zero]

omit W in
theorem ordinary_first_variational_state :
    0 < value (OrdinaryNeumann.weight D) hd ho hb hc hn 0 ∧
    (∀ u : space (OrdinaryNeumann.weight D),
      value (OrdinaryNeumann.weight D) hd ho hb hc hn 0 *
        ‖scalarMap (OrdinaryNeumann.weight D) u.val‖ ^ 2 ≤
        energy (OrdinaryNeumann.weight D) u.val u.val) ∧
    ∃ v : space (OrdinaryNeumann.weight D),
      Variational.IsEigenfunction (V := space (OrdinaryNeumann.weight D)) (H := ScalarL2 (OrdinaryNeumann.weight D)) (inclusion (OrdinaryNeumann.weight D))
        (value (OrdinaryNeumann.weight D) hd ho hb hc hn 0) v ∧
      (∀ᵐ x ∂(OrdinaryNeumann.weight D).measure, 0 ≤ scalarMap (OrdinaryNeumann.weight D) v.val x) ∧
      0 < ∫ x, scalarMap (OrdinaryNeumann.weight D) v.val x ∂(OrdinaryNeumann.weight D).measure :=
  ⟨ordinary_ground_positive hd ho hb hc hn, ground_lower_bound (OrdinaryNeumann.weight D) hd ho hb hc hn,
    exists_nonnegative_ground_positive_mean (OrdinaryNeumann.weight D) hd ho hb hc hn⟩

end HotSpots.Dirichlet
