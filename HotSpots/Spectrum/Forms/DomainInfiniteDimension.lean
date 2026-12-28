import HotSpots.Sobolev.Compactness.ConvexCompactInclusion

/-!
# Infinite dimension of the actual scalar L² spaces

An infinite open domain contains infinitely many disjoint nonempty open sets.
Their positive-measure indicators give an infinite independent L² family.
-/

noncomputable section
set_option autoImplicit false

open MeasureTheory Set

namespace HotSpots

theorem l2_not_finiteDimensional_of_disjoint {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (S : ℕ → Set α)
    (hm : ∀ n, MeasurableSet (S n)) (hp : ∀ n, 0 < μ (S n))
    (hd : Pairwise fun i j => Disjoint (S i) (S j)) : ¬ FiniteDimensional ℝ (Lp ℝ 2 μ) := by
  let e (n : ℕ) : Lp ℝ 2 μ := indicatorConstLp 2 (hm n) (measure_ne_top μ _) (1 : ℝ)
  have he (i j : ℕ) : inner ℝ (e i) (e j) = μ.real (S i ∩ S j) :=
    L2.real_inner_indicatorConstLp_one_indicatorConstLp_one (hm i) (hm j)
  have hne (i : ℕ) : e i ≠ 0 := by
    apply real_inner_self_pos.mp
    rw [he, inter_self]
    exact ENNReal.toReal_pos (hp i).ne' (measure_ne_top μ _)
  have ho : Pairwise fun i j => inner ℝ (e i) (e j) = 0 := by
    intro i j hij
    rw [he, (hd hij).inter_eq, measureReal_empty]
  have hli : LinearIndependent ℝ e := linearIndependent_of_ne_zero_of_inner_eq_zero hne ho
  intro hfin
  let : FiniteDimensional ℝ (Lp ℝ 2 μ) := hfin
  exact Module.Finite.not_linearIndependent_of_infinite e hli

namespace Sobolev

variable {d : ℕ} {K : Set (Space d)}

theorem domain_infinite (hd : 0 < d) (ho : IsOpen K) (hn : K.Nonempty) : K.Infinite := by
  let : NeZero d := ⟨hd.ne'⟩
  intro hfin
  exact (ho.measure_pos volume hn).ne' (hfin.measure_zero volume)

theorem scalarL2_not_finiteDimensional (hd : 0 < d) (ho : IsOpen K)
    (hb : Bornology.IsBounded K) (hn : K.Nonempty) : ¬ FiniteDimensional ℝ (ScalarL2 K) := by
  let : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hb.measure_lt_top (μ := volume)⟩
  let : Infinite K := (domain_infinite hd ho hn).to_subtype
  obtain ⟨U, hUn, hUo, hUd⟩ := exists_seq_infinite_isOpen_pairwise_disjoint K
  let S (n : ℕ) : Set (Space d) := Subtype.val '' U n
  have hSo (n : ℕ) : IsOpen (S n) := ho.isOpenMap_subtype_val _ (hUo n)
  have hSK (n : ℕ) : S n ⊆ K := by
    rintro _ ⟨x, _, rfl⟩
    exact x.property
  have hSp (n : ℕ) : 0 < (volume.restrict K) (S n) := by
    rw [Measure.restrict_apply (hSo n).measurableSet, inter_eq_left.mpr (hSK n)]
    exact (hSo n).measure_pos volume ((hUn n).nonempty.image _)
  have hSd : Pairwise fun i j => Disjoint (S i) (S j) := by
    intro i j hij
    apply disjoint_left.mpr
    rintro x ⟨y, hy, hyx⟩ ⟨z, hz, hzx⟩
    have hyz : y = z := Subtype.ext (hyx.trans hzx.symm)
    exact disjoint_left.mp (hUd hij) hy (hyz ▸ hz)
  exact l2_not_finiteDimensional_of_disjoint (volume.restrict K) S
    (fun n => (hSo n).measurableSet) hSp hSd

end Sobolev

namespace WeightedSobolev

variable {d : ℕ} {K : Set (Space d)}

theorem scalarL2_not_finiteDimensional (w : Weight K) (hd : 0 < d) (ho : IsOpen K)
    (hb : Bornology.IsBounded K) (hn : K.Nonempty) : ¬ FiniteDimensional ℝ (ScalarL2 w) := by
  intro hfin
  let : FiniteDimensional ℝ (ScalarL2 w) := hfin
  exact Sobolev.scalarL2_not_finiteDimensional hd ho hb hn
    ((w.lpEquiv ℝ).symm.toLinearEquiv.finiteDimensional)

end WeightedSobolev
end HotSpots
