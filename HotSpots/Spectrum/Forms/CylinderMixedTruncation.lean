import HotSpots.Spectrum.Forms.CylinderMixedSpace

/-! Truncations preserve the constructed mixed trace kernel. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.Cylinder

open WeightedSobolev

variable {n : ℕ} {A : ℝ} {B : Set (Space n)} (hA : 0 < A) (ho : IsOpen B)
  (hb : Bornology.IsBounded B) (hc : Convex ℝ B) (hn : B.Nonempty)
  (W : Weight (domain A B))

theorem mixedSpace_comp (u v : graph W) (hu : u ∈ mixedSpace hA ho hb hc hn W)
    {F : ℝ → ℝ} (hF : Continuous F) (hF0 : F 0 = 0)
    (he : scalarMap W v =ᵐ[W.measure] (fun z => F (scalarMap W u z))) :
    v ∈ mixedSpace hA ho hb hc hn W := by
  have htu : weightedTrace hA ho hb hc hn W false u =ᵐ[volume.restrict B] (fun _ => 0) := by
    rw [(mem_mixedSpace hA ho hb hc hn W u).mp hu]
    exact Lp.coeFn_zero _ _ _
  apply (mem_mixedSpace hA ho hb hc hn W v).mpr
  apply Lp.ext
  filter_upwards [weightedTrace_comp hA ho hb hc hn W false u v hF he, htu,
    Lp.coeFn_zero ℝ 2 (volume.restrict B)] with y hv hu0 hz
  rw [hv, hu0, hF0, hz, Pi.zero_apply]

theorem absolute_mem_mixedSpace (u : mixedSpace hA ho hb hc hn W) :
    absolute W (domain_open ho) (domain_bounded hb) (domain_convex hc) (domain_nonempty hA hn) u.val ∈
      mixedSpace hA ho hb hc hn W :=
  mixedSpace_comp hA ho hb hc hn W u.val _ u.property continuous_abs (abs_zero)
    (absolute_scalar W (domain_open ho) (domain_bounded hb) (domain_convex hc) (domain_nonempty hA hn) u.val)

theorem positivePart_mem_mixedSpace (u : mixedSpace hA ho hb hc hn W) :
    positivePart W (domain_open ho) (domain_bounded hb) (domain_convex hc) (domain_nonempty hA hn) u.val ∈
      mixedSpace hA ho hb hc hn W :=
  mixedSpace_comp hA ho hb hc hn W u.val _ u.property (continuous_id.max continuous_const) (max_self 0)
    (positivePart_scalar W (domain_open ho) (domain_bounded hb) (domain_convex hc) (domain_nonempty hA hn) u.val)

theorem negativePart_mem_mixedSpace (u : mixedSpace hA ho hb hc hn W) :
    negativePart W (domain_open ho) (domain_bounded hb) (domain_convex hc) (domain_nonempty hA hn) u.val ∈
      mixedSpace hA ho hb hc hn W :=
  mixedSpace_comp hA ho hb hc hn W u.val _ u.property (continuous_id.neg.max continuous_const) (by simp)
    (negativePart_scalar W (domain_open ho) (domain_bounded hb) (domain_convex hc) (domain_nonempty hA hn) u.val)

theorem shiftedPositivePart_mem_mixedSpace (c : ℝ) (hc0 : 0 ≤ c) (u : mixedSpace hA ho hb hc hn W) :
    shiftedPositivePart W (domain_open ho) (domain_bounded hb) (domain_convex hc) (domain_nonempty hA hn) c u.val ∈
      mixedSpace hA ho hb hc hn W :=
  mixedSpace_comp hA ho hb hc hn W u.val _ u.property ((continuous_id.sub continuous_const).max continuous_const)
    (by change max (0 - c) 0 = 0; exact max_eq_right (sub_nonpos.mpr hc0))
    (shiftedPositivePart_scalar W (domain_open ho) (domain_bounded hb) (domain_convex hc) (domain_nonempty hA hn) c u.val)

def mixedAbsolute (u : mixedSpace hA ho hb hc hn W) : mixedSpace hA ho hb hc hn W :=
  ⟨absolute W (domain_open ho) (domain_bounded hb) (domain_convex hc) (domain_nonempty hA hn) u.val,
    absolute_mem_mixedSpace hA ho hb hc hn W u⟩

def mixedPositivePart (u : mixedSpace hA ho hb hc hn W) : mixedSpace hA ho hb hc hn W :=
  ⟨positivePart W (domain_open ho) (domain_bounded hb) (domain_convex hc) (domain_nonempty hA hn) u.val,
    positivePart_mem_mixedSpace hA ho hb hc hn W u⟩

def mixedNegativePart (u : mixedSpace hA ho hb hc hn W) : mixedSpace hA ho hb hc hn W :=
  ⟨negativePart W (domain_open ho) (domain_bounded hb) (domain_convex hc) (domain_nonempty hA hn) u.val,
    negativePart_mem_mixedSpace hA ho hb hc hn W u⟩

def mixedShiftedPositivePart (c : ℝ) (hc0 : 0 ≤ c) (u : mixedSpace hA ho hb hc hn W) :
    mixedSpace hA ho hb hc hn W :=
  ⟨shiftedPositivePart W (domain_open ho) (domain_bounded hb) (domain_convex hc) (domain_nonempty hA hn) c u.val,
    shiftedPositivePart_mem_mixedSpace hA ho hb hc hn W c hc0 u⟩

end HotSpots.Cylinder
