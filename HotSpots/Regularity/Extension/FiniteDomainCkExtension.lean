import HotSpots.Regularity.Extension.FiniteBoxChartCover
import HotSpots.Regularity.Extension.FiniteCkHigherOrder

/-! A bounded linear C^k extension and unique closure representative are
constructed from finitely many actual local H^(d+k) arrays. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000
open MeasureTheory Set Filter
open scoped ContDiff

namespace HotSpots.FiniteBoxChartCover
variable {n k : ℕ} {ι : Type*} [Fintype ι] {D : Set (Space (n + 1))}

structure CkExtension (C : FiniteBoxChartCover ι n D) (k : ℕ) where
  value : WeakArray.ChartArrays C.outer (n + 1 + k) →ₗ[ℝ] (Space (n + 1) → ℝ)
  regular : ∀ u, ContDiff ℝ k (value u)
  bound : ℝ
  bound_nonneg : 0 ≤ bound
  derivative_bound : ∀ u (w : List (Fin (n + 1))), w.length ≤ k → ∀ x,
    ‖iteratedPartial (value u) w x‖ ≤ bound * ‖u‖
  compact : ∀ u, HasCompactSupport (value u)
  agreement : ∀ u (f : Space (n + 1) → ℝ), C.Represents u f →
    value u =ᵐ[volume.restrict D] f

theorem exists_ck_extension (C : FiniteBoxChartCover ι n D)
    (hD : IsOpen D) (hbD : Bornology.IsBounded D) (k : ℕ) : Nonempty (CkExtension C k) := by
  obtain ⟨φ, hφ, _, hone⟩ := exists_finite_smooth_partition hbD.isCompact_closure
    C.patch C.patch_open C.patch_bounded C.cover
  obtain ⟨E⟩ := C.local_extensions (m := n + 1 + k)
  obtain ⟨F⟩ := WeakArray.chartAssembly_ck E φ
  refine ⟨⟨F.value, F.regular, F.bound, F.bound_nonneg, F.derivative_bound, F.compact, ?_⟩⟩
  intro u f hf
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (subset_univ D) (F.agreement u),
    WeakArray.chartAssembly_agreement hD E C.patch_open C.patch_inside φ hφ
      (fun x hx => hone x (subset_closure hx)) u (C.represents_on_patch u hf)] with x h₁ h₂
  exact h₁.trans h₂

theorem CkExtension.closure_unique {C : FiniteBoxChartCover ι n D} (E : CkExtension C k)
    (hD : IsOpen D) (u : WeakArray.ChartArrays C.outer (n + 1 + k))
    {f g : Space (n + 1) → ℝ} (hf : C.Represents u f)
    (hg : ContinuousOn g (closure D)) (hae : g =ᵐ[volume.restrict D] f) :
    EqOn (E.value u) g (closure D) := by
  apply DomainBasics.continuous_representatives_agree hD (E.regular u).continuous.continuousOn hg
  filter_upwards [E.agreement u f hf, hae] with x h₁ h₂
  exact h₁.trans h₂.symm

def localize (C : FiniteBoxChartCover ι n D) (hD : IsOpen D) (hbD : Bornology.IsBounded D)
    (m : ℕ) : WeakArray.graph D m →L[ℝ] WeakArray.ChartArrays C.outer m :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun i => WeakArray.graph (C.outer i) m)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i =>
      (WeakArray.restrictL (C.inside i) (chartBox_open _ _ _).measurableSet).comp
        ((C.coordinate i).pullback hD hbD))

theorem localize_represents (C : FiniteBoxChartCover ι n D) (hD : IsOpen D)
    (hbD : Bornology.IsBounded D) {m : ℕ} (u : WeakArray.graph D m) :
    C.Represents (C.localize hD hbD m u) (WeakArray.scalarMap D m u) := by
  intro i
  filter_upwards [WeakArray.restrict_component_ae (C.inside i) ((C.coordinate i).pullback hD hbD u)
      (WeakArray.root (n + 1) m),
    ae_restrict_of_ae_restrict_of_subset (C.inside i) ((C.coordinate i).pullback_ae hD hbD u)] with x h₁ h₂
  exact h₁.trans h₂

theorem global_ck_extension (C : FiniteBoxChartCover ι n D) (hD : IsOpen D)
    (hbD : Bornology.IsBounded D) (k : ℕ) : Nonempty (WeakArray.CkExtensionData D D k) := by
  obtain ⟨E⟩ := C.exists_ck_extension hD hbD k
  let P := C.localize hD hbD (n + 1 + k)
  refine ⟨{ value := E.value.comp P.toLinearMap
            regular := fun u => E.regular (P u)
            agreement := fun u => E.agreement (P u) _ (C.localize_represents hD hbD u)
            bound := E.bound * ‖P‖
            bound_nonneg := mul_nonneg E.bound_nonneg (norm_nonneg P)
            derivative_bound := ?_
            compact := fun u => E.compact (P u) }⟩
  intro u w hw x
  exact (E.derivative_bound (P u) w hw x).trans (by
    calc E.bound * ‖P u‖ ≤ E.bound * (‖P‖ * ‖u‖) :=
        mul_le_mul_of_nonneg_left (P.le_opNorm u) E.bound_nonneg
      _ = (E.bound * ‖P‖) * ‖u‖ := (mul_assoc _ _ _).symm)

end HotSpots.FiniteBoxChartCover
