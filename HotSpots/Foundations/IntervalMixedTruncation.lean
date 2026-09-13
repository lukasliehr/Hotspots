import HotSpots.Foundations.IntervalWeightedEvaluation
import HotSpots.Foundations.ShiftedTruncationTests

/-! Truncations preserve the constructed mixed trace kernel. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.Interval

open WeightedSobolev

variable {A : ℝ} (hA : 0 < A) (W : Weight (domain A))

theorem weightedRepresentative_comp (u v : graph W) {F : ℝ → ℝ} (hF : Continuous F)
    (he : scalarMap W v =ᵐ[W.measure] (fun z => F (scalarMap W u z))) :
    EqOn (weightedRepresentative hA W v) (fun x => F (weightedRepresentative hA W u x)) (Icc 0 A) := by
  apply weightedRepresentative_eq hA W v
    (hF.comp_continuousOn (weightedRepresentative_continuous hA W u))
  have ht := (RealLine.point_restrict (Ioo 0 A)).quasiMeasurePreserving.ae_eq (W.ae_iff.mp he)
  filter_upwards [weightedRepresentative_ae hA W u, ht] with x hu hv
  exact (congrArg F hu).trans hv.symm

theorem mixedSpace_comp (u v : graph W) (hu : u ∈ mixedSpace hA W)
    {F : ℝ → ℝ} (hF : Continuous F) (hF0 : F 0 = 0)
    (he : scalarMap W v =ᵐ[W.measure] (fun z => F (scalarMap W u z))) :
    v ∈ mixedSpace hA W := by
  change weightedRepresentative hA W v 0 = 0
  rw [weightedRepresentative_comp hA W u v hF he ⟨le_rfl, hA.le⟩]
  change F (weightedLeftTrace hA W u) = 0
  rw [(mem_mixedSpace hA W u).mp hu, hF0]

theorem absolute_mem_mixedSpace (u : mixedSpace hA W) :
    absolute W (domain_open A) (domain_bounded A) (domain_convex A) (domain_nonempty hA) u.val ∈
      mixedSpace hA W :=
  mixedSpace_comp hA W u.val _ u.property continuous_abs (abs_zero)
    (absolute_scalar W (domain_open A) (domain_bounded A) (domain_convex A) (domain_nonempty hA) u.val)

theorem positivePart_mem_mixedSpace (u : mixedSpace hA W) :
    positivePart W (domain_open A) (domain_bounded A) (domain_convex A) (domain_nonempty hA) u.val ∈
      mixedSpace hA W :=
  mixedSpace_comp hA W u.val _ u.property (continuous_id.max continuous_const) (max_self 0)
    (positivePart_scalar W (domain_open A) (domain_bounded A) (domain_convex A) (domain_nonempty hA) u.val)

theorem negativePart_mem_mixedSpace (u : mixedSpace hA W) :
    negativePart W (domain_open A) (domain_bounded A) (domain_convex A) (domain_nonempty hA) u.val ∈
      mixedSpace hA W :=
  mixedSpace_comp hA W u.val _ u.property (continuous_id.neg.max continuous_const) (by simp)
    (negativePart_scalar W (domain_open A) (domain_bounded A) (domain_convex A) (domain_nonempty hA) u.val)

theorem shiftedPositivePart_mem_mixedSpace (c : ℝ) (hc0 : 0 ≤ c) (u : mixedSpace hA W) :
    shiftedPositivePart W (domain_open A) (domain_bounded A) (domain_convex A) (domain_nonempty hA) c u.val ∈
      mixedSpace hA W :=
  mixedSpace_comp hA W u.val _ u.property ((continuous_id.sub continuous_const).max continuous_const)
    (by change max (0 - c) 0 = 0; exact max_eq_right (sub_nonpos.mpr hc0))
    (shiftedPositivePart_scalar W (domain_open A) (domain_bounded A) (domain_convex A) (domain_nonempty hA) c u.val)

def mixedAbsolute (u : mixedSpace hA W) : mixedSpace hA W :=
  ⟨absolute W (domain_open A) (domain_bounded A) (domain_convex A) (domain_nonempty hA) u.val,
    absolute_mem_mixedSpace hA W u⟩

def mixedPositivePart (u : mixedSpace hA W) : mixedSpace hA W :=
  ⟨positivePart W (domain_open A) (domain_bounded A) (domain_convex A) (domain_nonempty hA) u.val,
    positivePart_mem_mixedSpace hA W u⟩

def mixedNegativePart (u : mixedSpace hA W) : mixedSpace hA W :=
  ⟨negativePart W (domain_open A) (domain_bounded A) (domain_convex A) (domain_nonempty hA) u.val,
    negativePart_mem_mixedSpace hA W u⟩

def mixedShiftedPositivePart (c : ℝ) (hc0 : 0 ≤ c) (u : mixedSpace hA W) :
    mixedSpace hA W :=
  ⟨shiftedPositivePart W (domain_open A) (domain_bounded A) (domain_convex A) (domain_nonempty hA) c u.val,
    shiftedPositivePart_mem_mixedSpace hA W c hc0 u⟩

end HotSpots.Interval
