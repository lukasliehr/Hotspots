import HotSpots.Sobolev.Cylinder.CylinderTraceMap

/-! The constructed endpoint maps agree with continuous boundary values,
fix scalar constants and vanish on compact interior test representatives. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.Cylinder

theorem point_mem_closure {n : ℕ} {A : ℝ} {B : Set (Space n)} (hA : 0 < A)
    {s : ℝ} (hs : s ∈ Icc 0 A) {y : Space n} (hy : y ∈ closure B) :
    point n (s, y) ∈ closure (domain A B) := by
  change point n (s, y) ∈ closure ((coordinate n).toHomeomorph ⁻¹' (Ioo 0 A ×ˢ B))
  rw [← (coordinate n).toHomeomorph.preimage_closure (Ioo 0 A ×ˢ B)]
  change coordinate n (point n (s, y)) ∈ closure (Ioo 0 A ×ˢ B)
  rw [coordinate_point, closure_prod_eq, closure_Ioo (ne_of_lt hA)]
  exact ⟨hs, hy⟩

theorem endpoint_not_mem_domain {n : ℕ} (A : ℝ) (B : Set (Space n)) (right : Bool) (y : Space n) :
    point n (endpoint A right, y) ∉ domain A B := by
  cases right <;> simp [domain, endpoint]

variable {n : ℕ} {A : ℝ} {B : Set (Space n)} (hA : 0 < A) (ho : IsOpen B)
  (hb : Bornology.IsBounded B) (hc : Convex ℝ B) (hn : B.Nonempty) (right : Bool)
include hA ho hb hc hn

theorem traceValue_of_continuous {f : Space (n + 1) → ℝ} {G : Space (n + 1) → Space (n + 1)}
    (hf : HasH1Gradient (domain A B) f G) (hfc : ContinuousOn f (closure (domain A B))) :
    traceValue A right f G =ᵐ[volume.restrict B] (fun y => f (point n (endpoint A right, y))) := by
  filter_upwards [weak_pair_sections hA ho hb hc hn hf, ae_restrict_mem ho.measurableSet] with y hfy hy
  have hsec : ContinuousOn (fun s : ℝ => f (point n (s, y))) (Icc 0 A) :=
    hfc.comp ((point n).continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
      (fun s hs => point_mem_closure hA hs (subset_closure hy))
  exact traceValue_eq_of_continuous hA right hfy hsec EventuallyEq.rfl

theorem trace_of_continuous_rep (u : Sobolev.graph (domain A B)) {f : Space (n + 1) → ℝ}
    (hfc : ContinuousOn f (closure (domain A B)))
    (he : Sobolev.scalarMap (domain A B) u =ᵐ[volume.restrict (domain A B)] f) :
    trace hA ho hb hc hn right u =ᵐ[volume.restrict B] (fun y => f (point n (endpoint A right, y))) := by
  have hf := (Sobolev.hasH1Gradient u).congr he EventuallyEq.rfl
  exact (trace_ae hA ho hb hc hn right u).trans
    ((traceValue_congr_ae hA ho hb hc hn right (Sobolev.hasH1Gradient u) hf he).trans
      (traceValue_of_continuous hA ho hb hc hn right hf hfc))

theorem trace_ofHasH1Gradient {f : Space (n + 1) → ℝ} {G : Space (n + 1) → Space (n + 1)}
    (hf : HasH1Gradient (domain A B) f G) (hfc : ContinuousOn f (closure (domain A B))) :
    trace hA ho hb hc hn right (Sobolev.ofHasH1Gradient hf) =ᵐ[volume.restrict B]
      (fun y => f (point n (endpoint A right, y))) :=
  trace_of_continuous_rep hA ho hb hc hn right _ hfc (Sobolev.scalar_ofHasH1Gradient hf)

theorem trace_constant_ae (u : Sobolev.graph (domain A B)) (c : ℝ)
    (he : Sobolev.scalarMap (domain A B) u =ᵐ[volume.restrict (domain A B)] (fun _ => c)) :
    trace hA ho hb hc hn right u =ᵐ[volume.restrict B] (fun _ => c) :=
  trace_of_continuous_rep hA ho hb hc hn right u continuousOn_const he

theorem trace_zero_of_supported (u : Sobolev.graph (domain A B)) {f : Space (n + 1) → ℝ}
    (hfc : Continuous f) (hs : tsupport f ⊆ domain A B)
    (he : Sobolev.scalarMap (domain A B) u =ᵐ[volume.restrict (domain A B)] f) :
    trace hA ho hb hc hn right u = 0 := by
  apply Lp.ext
  filter_upwards [trace_of_continuous_rep hA ho hb hc hn right u hfc.continuousOn he,
    Lp.coeFn_zero ℝ 2 (volume.restrict B)] with y hy hz
  rw [hy, hz, Pi.zero_apply]
  exact image_eq_zero_of_notMem_tsupport (fun hx => endpoint_not_mem_domain A B right y (hs hx))

end HotSpots.Cylinder
