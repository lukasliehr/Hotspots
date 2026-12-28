import HotSpots.Regularity.DifferenceQuotients.WeakDifferenceConverse
import HotSpots.Regularity.DifferenceQuotients.WeakPartialRestriction

/-! Uniformly bounded local weak derivatives patch across an exhaustion.
Compact tests identify the constructed limit; uniqueness identifies every restriction. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology

namespace HotSpots.WeakPartial
variable {d : ℕ} {D U : Set (Space d)} {v : Space d}

theorem extended_test_identity (hU : MeasurableSet U) (hUD : U ⊆ D)
    (f : Scalar D) (g : Scalar U) (hg : HasWeakPartial U v f g)
    (φ : Sobolev.Test D) (hs : tsupport φ ⊆ U) :
    inner ℝ f (φ.scalar v) + inner ℝ
      (L2Restriction.extend hU (Measure.restrict_restrict_of_subset hUD).symm g) (testValue φ) = 0 := by
  have hμ : volume.restrict U = (volume.restrict D).restrict U :=
    (Measure.restrict_restrict_of_subset hUD).symm
  rw [inner_testPartial, L2Restriction.extend_inner hU hμ]
  have hi : (∫ x in U, inner ℝ (g x) (testValue φ x)) = ∫ x in U, g x * φ x := by
    apply integral_congr_ae
    filter_upwards [(testValue_ae φ).filter_mono
      (ae_mono (Measure.restrict_mono_set volume hUD))] with x hx
    simp only [hx, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [hi]
  have he (S : Set (Space d)) (hS : tsupport φ ⊆ S) :
      (∫ x in S, f x * fderiv ℝ φ x v) = ∫ x, f x * fderiv ℝ φ x v := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [fderiv_of_notMem_tsupport ℝ (fun hh => hx (hS hh))]
    simp
  rw [he D φ.supported, ← he U hs]
  exact add_eq_zero_iff_eq_neg.mpr (hg.2.2 ⟨φ, φ.smooth, φ.compact, hs⟩)

theorem exists_on_exhaustion {ι : Type*} [Countable ι]
    (b : HilbertBasis ι ℝ (Scalar D)) (f : Scalar D)
    {Dj : ℕ → Set (Space d)} (hj : ∀ j, MeasurableSet (Dj j)) (hsub : ∀ j, Dj j ⊆ D)
    (hcompact : ∀ K : Set (Space d), IsCompact K → K ⊆ D → ∀ᶠ j in atTop, K ⊆ Dj j)
    (g : ∀ j, Scalar (Dj j)) (hg : ∀ j, HasWeakPartial (Dj j) v f (g j))
    {C : ℝ} (hC : ∀ j, ‖g j‖ ≤ C) :
    ∃ G : Scalar D, HasWeakPartial D v f G ∧ ‖G‖ ≤ C := by
  let z : ℕ → Scalar D := fun j => L2Restriction.extend (hj j)
    (Measure.restrict_restrict_of_subset (hsub j)).symm (g j)
  have hz (j : ℕ) : ‖z j‖ ≤ C := by
    dsimp only [z]
    rw [L2Restriction.extend_norm]
    exact hC j
  obtain ⟨G, ns, hns, hw⟩ := HilbertWeak.exists_weak_subsequence b z hz
  refine ⟨G, (pairing_iff f G v).mpr ?_, HilbertWeak.norm_le_of_bound hw (fun j => hz (ns j))⟩
  intro φ
  have ht := (tendsto_const_nhds (x := inner ℝ f (φ.scalar v))).add (hw (testValue φ))
  have he : ∀ᶠ j in atTop, inner ℝ f (φ.scalar v) + inner ℝ (z (ns j)) (testValue φ) = 0 := by
    filter_upwards [hns.tendsto_atTop.eventually (hcompact (tsupport φ) φ.compact φ.supported)] with j hsupport
    exact extended_test_identity (hj (ns j)) (hsub (ns j)) f (g (ns j)) (hg (ns j)) φ hsupport
  exact tendsto_nhds_unique ht (tendsto_const_nhds.congr' (he.mono fun _ hj => hj.symm))

end HotSpots.WeakPartial
