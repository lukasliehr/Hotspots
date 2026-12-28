import HotSpots.Barrel.Geometry.BarrelGeometry
import HotSpots.Barrel.OuterTrace.RelativeSupportExtension

/-! An inner closed barrel stays away from the artificial outer interface,
even where it meets the vertical boundary of the target cylinder. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Metric Filter
open scoped Topology

namespace HotSpots.Barrel
variable {k p : ℕ} {D : Set (Space k)} {R : Space k → ℝ}

def outerCylinder (p : ℕ) (D : Set (Space k)) : Set (Space (k + p)) :=
  {z | (coordinates k p z).1 ∈ D}

def innerBarrelSupport (p : ℕ) (D : Set (Space k)) (R : Space k → ℝ)
    (delta : ℝ) : Set (Space (k + p)) :=
  closure (domain p D (fun x => (1 - delta) * R x))

theorem domain_subset_outerCylinder : domain p D R ⊆ outerCylinder p D :=
  fun _ hz => hz.1

theorem outerCylinder_open (ho : IsOpen D) : IsOpen (outerCylinder p D) :=
  ho.preimage (continuous_fst.comp (coordinates k p).continuous)

theorem innerBarrelSupport_compact (hD : Bornology.IsBounded D)
    (hR : ContinuousOn R (closure D)) (delta : ℝ) :
    IsCompact (innerBarrelSupport p D R delta) :=
  (domain_bounded p hD (continuousOn_const.mul hR)).isCompact_closure

theorem mem_innerBarrelSupport (hR : ContinuousOn R (closure D))
    (hpos : ∀ x ∈ closure D, 0 < R x) {delta : ℝ} (hd : delta < 1)
    {z : Space (k + p)} :
    z ∈ innerBarrelSupport p D R delta ↔
      (coordinates k p z).1 ∈ closure D ∧
        ‖(coordinates k p z).2‖ ≤ (1 - delta) * R (coordinates k p z).1 := by
  have hr : ContinuousOn (fun x => (1 - delta) * R x) (closure D) := continuousOn_const.mul hR
  rw [innerBarrelSupport, domain_closure p hr
    (fun x hx => mul_pos (sub_pos.mpr hd) (hpos x hx))]
  rfl

theorem innerBarrelSupport_avoids_interface (hR : ContinuousOn R (closure D))
    (hpos : ∀ x ∈ closure D, 0 < R x)
    {delta : ℝ} (hd0 : 0 < delta) (hd1 : delta < 1) :
    ∀ z ∈ innerBarrelSupport p D R delta,
      z ∉ closure (outerCylinder p D \ domain p D R) := by
  let A : Set (Space k × Space p) :=
    {q | q.1 ∈ closure D ∧ R q.1 ≤ ‖q.2‖}
  have hc : IsClosed A :=
    (isClosed_closure.preimage continuous_fst).isClosed_le
      (hR.comp continuousOn_fst Subset.rfl) continuous_snd.norm.continuousOn
  have hs : outerCylinder p D \ domain p D R ⊆ (coordinates k p) ⁻¹' A := by
    intro z hz
    refine ⟨subset_closure hz.1, ?_⟩
    exact not_lt.mp (fun hlt => hz.2 ⟨hz.1, hlt⟩)
  have hcl := closure_minimal hs (hc.preimage (coordinates k p).continuous)
  intro z hz hzcl
  have hin := (mem_innerBarrelSupport hR hpos hd1).mp hz
  have hout := hcl hzcl
  have hr := hpos (coordinates k p z).1 hin.1
  have hstrict : (1 - delta) * R (coordinates k p z).1 <
      R (coordinates k p z).1 := by nlinarith
  exact (not_lt_of_ge hout.2) (hin.2.trans_lt hstrict)

theorem inner_supported_zero_extension (ho : IsOpen D)
    (hD : Bornology.IsBounded D) (hR : ContinuousOn R (closure D))
    (hpos : ∀ x ∈ closure D, 0 < R x)
    {delta : ℝ} (hd0 : 0 < delta) (hd1 : delta < 1)
    {f : Space (k + p) → ℝ} {G : Space (k + p) → Space (k + p)}
    (hf : HasH1Gradient (domain p D R) f G)
    (hz : ∀ᵐ z ∂volume.restrict (domain p D R),
      z ∉ innerBarrelSupport p D R delta → f z = 0) :
    HasH1Gradient (outerCylinder p D)
      ((domain p D R).indicator f) ((domain p D R).indicator G) :=
  hf.extend_of_relative_compact_support (domain_open p ho hR)
    domain_subset_outerCylinder (innerBarrelSupport_compact hD hR delta)
    (innerBarrelSupport_avoids_interface hR hpos hd0 hd1) hz

end HotSpots.Barrel
