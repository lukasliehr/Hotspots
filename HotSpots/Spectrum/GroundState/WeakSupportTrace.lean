import HotSpots.Spectrum.Forms.CylinderMixedSpace

/-! Weak functions supported in the cylinder interior have zero endpoint traces. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots

theorem continuous_rep_zero_of_open_zero {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    [OpensMeasurableSpace α] (μ : Measure α) [μ.IsOpenPosMeasure]
    {S U : Set α} (hS : IsOpen S) (hU : IsOpen U) {f g : α → ℝ}
    (hg : ContinuousOn g (closure S)) (he : g =ᵐ[μ.restrict S] f)
    (hz : ∀ y ∈ U, f y = 0) {x : α} (hx : x ∈ closure S) (hxU : x ∈ U) : g x = 0 := by
  have hlocal : g =ᵐ[μ.restrict (U ∩ S)] (fun _ => (0 : ℝ)) := by
    filter_upwards [he.filter_mono (ae_mono (Measure.restrict_mono inter_subset_right le_rfl)),
      ae_restrict_mem (hU.inter hS).measurableSet] with y hy hyUS
    rw [hy, hz y hyUS.1]
  have hEq : EqOn g (fun _ => (0 : ℝ)) (U ∩ S) :=
    Measure.eqOn_open_of_ae_eq hlocal (hU.inter hS)
      (hg.mono (inter_subset_right.trans subset_closure)) continuousOn_const
  have hclosure : EqOn g (fun _ => (0 : ℝ)) (closure (U ∩ S)) :=
    hEq.of_subset_closure (hg.mono (closure_mono inter_subset_right)) continuousOn_const
      subset_closure (Subset.refl _)
  exact hclosure (hU.inter_closure ⟨hxU, hx⟩)

namespace Cylinder

theorem traceValue_zero_of_supported_section {n : ℕ} {A : ℝ} {B : Set (Space n)}
    (hA : 0 < A) (right : Bool) {f : Space (n + 1) → ℝ} {G : Space (n + 1) → Space (n + 1)}
    {y : Space n} (hy : RealLine.HasWeakDerivative (Ioo 0 A) (fun x => f (point n (x, y)))
      (fun x => axial n (G (point n (x, y))))) (hs : tsupport f ⊆ domain A B) :
    traceValue A right f G y = 0 := by
  rw [traceValue_eq_representative hA right hy]
  have hpath : Continuous (fun s : ℝ => point n (s, y)) :=
    (point n).continuous.comp (continuous_id.prodMk continuous_const)
  apply continuous_rep_zero_of_open_zero volume (S := Ioo 0 A) isOpen_Ioo
    ((isClosed_tsupport f).isOpen_compl.preimage hpath)
    (f := fun s => f (point n (s, y)))
  · simpa only [closure_Ioo hA.ne] using Interval.representative_continuous hA (sliceGraph A f G y)
  · exact sliceGraph_representative_ae hA hy
  · intro s hs
    exact image_eq_zero_of_notMem_tsupport hs
  · rw [closure_Ioo hA.ne]
    exact endpoint_mem hA.le right
  · exact fun hx => endpoint_not_mem_domain A B right y (hs hx)

variable {n : ℕ} {A : ℝ} {B : Set (Space n)} (hA : 0 < A) (ho : IsOpen B)
  (hb : Bornology.IsBounded B) (hc : Convex ℝ B) (hn : B.Nonempty) (right : Bool)

include hA ho hb hc hn in
theorem traceValue_zero_of_supported_weak {f : Space (n + 1) → ℝ}
    {G : Space (n + 1) → Space (n + 1)} (hf : HasH1Gradient (domain A B) f G)
    (hs : tsupport f ⊆ domain A B) : traceValue A right f G =ᵐ[volume.restrict B] (fun _ => (0 : ℝ)) :=
  (weak_pair_sections hA ho hb hc hn hf).mono fun _ hy => traceValue_zero_of_supported_section hA right hy hs

theorem weightedTrace_zero_of_supported_weak (W : WeightedSobolev.Weight (domain A B))
    (u : WeightedSobolev.graph W) {f : Space (n + 1) → ℝ} (hs : tsupport f ⊆ domain A B)
    (he : WeightedSobolev.scalarMap W u =ᵐ[W.measure] f) :
    weightedTrace hA ho hb hc hn W right u = 0 := by
  have hu := WeightedSobolev.hasH1Gradient W u
  have hf := hu.congr (W.ae_iff.mp he) EventuallyEq.rfl
  have hraw := traceValue_congr_ae hA ho hb hc hn right hu hf (W.ae_iff.mp he)
  apply Lp.ext
  exact ((weightedTrace_ae hA ho hb hc hn W right u).trans (hraw.trans
    (traceValue_zero_of_supported_weak hA ho hb hc hn right hf hs))).trans (Lp.coeFn_zero _ _ _).symm

theorem weak_supported_mem_mixedSpace (W : WeightedSobolev.Weight (domain A B))
    {f : Space (n + 1) → ℝ} {G : Space (n + 1) → Space (n + 1)}
    (hf : HasH1Gradient (domain A B) f G) (hs : tsupport f ⊆ domain A B) :
    WeightedSobolev.ofHasH1Gradient W hf ∈ mixedSpace hA ho hb hc hn W := by
  rw [mem_mixedSpace]
  exact weightedTrace_zero_of_supported_weak hA ho hb hc hn false W _ hs
    (WeightedSobolev.scalar_ofHasH1Gradient W hf)

end Cylinder
end HotSpots
