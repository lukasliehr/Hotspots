import HotSpots.Regularity.Elliptic.RawWeakOrder
import HotSpots.Regularity.DifferenceQuotients.SmoothCoefficientLocalization
import HotSpots.Regularity.DifferenceQuotients.LocalSmoothCoefficient

/-! Finite-order algebra for actual representatives: linear combinations,
and multiplication by smooth coefficients on a bounded coordinate domain. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ContDiff

namespace HotSpots.WeakArray
variable {d m : ℕ} {D : Set (Space d)} {f g η : Space d → ℝ}

theorem RawOrder.zero (D : Set (Space d)) (m : ℕ) : RawOrder D m (0 : Space d → ℝ) := by
  refine ⟨0, ?_⟩
  rw [map_zero]
  exact Lp.coeFn_zero ℝ 2 (volume.restrict D)

theorem RawOrder.add (hf : RawOrder D m f) (hg : RawOrder D m g) : RawOrder D m (f + g) := by
  obtain ⟨u, hu⟩ := hf
  obtain ⟨v, hv⟩ := hg
  refine ⟨u + v, ?_⟩
  rw [map_add]
  exact (Lp.coeFn_add _ _).trans (hu.add hv)

theorem RawOrder.neg (hf : RawOrder D m f) : RawOrder D m (-f) := by
  obtain ⟨u, hu⟩ := hf
  refine ⟨-u, ?_⟩
  rw [map_neg]
  exact (Lp.coeFn_neg _).trans hu.neg

theorem RawOrder.sub (hf : RawOrder D m f) (hg : RawOrder D m g) : RawOrder D m (f - g) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem RawOrder.smul (hf : RawOrder D m f) (c : ℝ) : RawOrder D m (c • f) := by
  obtain ⟨u, hu⟩ := hf
  refine ⟨c • u, ?_⟩
  rw [map_smul]
  exact (Lp.coeFn_smul c _).trans (hu.const_smul c)

theorem RawOrder.sum {I : Type*} (s : Finset I) (f : I → Space d → ℝ)
    (h : ∀ i ∈ s, RawOrder D m (f i)) : RawOrder D m (∑ i ∈ s, f i) := by
  classical
  revert h
  induction s using Finset.induction_on with
  | empty => intro _; simpa only [Finset.sum_empty] using RawOrder.zero D m
  | @insert i s hi ih =>
    intro h
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem RawOrder.smooth_mul (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hf : RawOrder D m f) (hη : ContDiff ℝ ∞ η) : RawOrder D m (fun x => η x * f x) := by
  obtain ⟨u, hu⟩ := hf
  obtain ⟨ζ, hζ⟩ := SmoothCutoff.exists_coefficient hb hη
  obtain ⟨v, hv⟩ := SmoothCutoff.exists_array ho ζ u
  refine ⟨v, ?_⟩
  rw [hv]
  filter_upwards [SmoothCutoff.multiply_ae ζ (scalarMap D m u), hu,
    ae_restrict_mem ho.measurableSet] with x hx hy hz
  rw [hx, hy, hζ x hz]

theorem RawOrder.local_smooth_mul {O : Set (Space d)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hO : IsOpen O) (hbO : Bornology.IsBounded O) (hDO : closure D ⊆ O)
    (hf : RawOrder D m f) (hη : ContDiffOn ℝ ∞ η O) : RawOrder D m (fun x => η x * f x) := by
  obtain ⟨ζ, hζ, _, he⟩ := Mollification.exists_smooth_extension hO hbO hb.isCompact_closure hDO hη
  apply (hf.smooth_mul ho hb hζ).congr
  filter_upwards [ae_restrict_mem ho.measurableSet] with x hx
  rw [he x (subset_closure hx)]

end HotSpots.WeakArray
