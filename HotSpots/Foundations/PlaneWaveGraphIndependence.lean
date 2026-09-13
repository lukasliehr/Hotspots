import HotSpots.Foundations.PlaneWaveGreen

/-! Linear independence of the actual weak graph plane-wave pairs. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set

namespace HotSpots.PlaneWave
open WeightedSobolev Dirichlet
variable {d : ℕ} {D : Set (Space d)}
variable (ho : IsOpen D) (hb : Bornology.IsBounded D)

theorem cosinePair_base (ξ : Space d) :
    (OrdinaryNeumann.weight D).toBase ℝ (scalarMap (OrdinaryNeumann.weight D) (cosinePair ho hb ξ)) =
      (cosine_memLp hb ξ).toLp (cosine ξ) := by
  let W := OrdinaryNeumann.weight D
  apply Lp.ext
  exact ((W.toBase_ae ℝ _).trans (W.ae_iff.mp (smoothPair_scalar ho hb (cosine ξ)
    ((cosine_contDiff ξ).of_le (by decide))))).trans (cosine_memLp hb ξ).coeFn_toLp.symm

theorem sinePair_base (ξ : Space d) :
    (OrdinaryNeumann.weight D).toBase ℝ (scalarMap (OrdinaryNeumann.weight D) (sinePair ho hb ξ)) =
      (sine_memLp hb ξ).toLp (sine ξ) := by
  let W := OrdinaryNeumann.weight D
  apply Lp.ext
  exact ((W.toBase_ae ℝ _).trans (W.ae_iff.mp (smoothPair_scalar ho hb (sine ξ)
    ((sine_contDiff ξ).of_le (by decide))))).trans (sine_memLp hb ξ).coeFn_toLp.symm

theorem graphPair_linearIndependent {ι : Type*} (ξ : ι → Space d) (hξ : Function.Injective ξ)
    (hn : D.Nonempty) :
    LinearIndependent ℝ (fun j => (cosinePair ho hb (ξ j), sinePair ho hb (ξ j))) := by
  let W := OrdinaryNeumann.weight D
  let L : graph W →ₗ[ℝ] Lp ℝ 2 (volume.restrict D) :=
    (W.toBase ℝ).toLinearMap.comp (scalarMap W).toLinearMap
  let LL := L.prodMap L
  apply LinearIndependent.of_comp LL
  have he : LL ∘ (fun j => (cosinePair ho hb (ξ j), sinePair ho hb (ξ j))) =
      (fun j => realPairLp D hb (ξ j)) := by
    funext j
    apply Prod.ext
    · exact cosinePair_base ho hb (ξ j)
    · exact sinePair_base ho hb (ξ j)
  rw [he]
  exact realPairLp_linearIndependent ξ hξ ho hn hb

theorem not_all_mem_finite_subspace {ι : Type*} [Infinite ι]
    (ξ : ι → Space d) (hξ : Function.Injective ξ) (hn : D.Nonempty)
    (S : Submodule ℝ (graph (OrdinaryNeumann.weight D))) [FiniteDimensional ℝ S] :
    ¬ (∀ j, cosinePair ho hb (ξ j) ∈ S ∧ sinePair ho hb (ξ j) ∈ S) := by
  intro h
  let v : ι → S × S := fun j => (⟨cosinePair ho hb (ξ j), (h j).1⟩,
    ⟨sinePair ho hb (ξ j), (h j).2⟩)
  have hi : LinearIndependent ℝ v :=
    LinearIndependent.of_comp (S.subtype.prodMap S.subtype) (graphPair_linearIndependent ho hb ξ hξ hn)
  exact Module.Finite.not_linearIndependent_of_infinite v hi

end HotSpots.PlaneWave
