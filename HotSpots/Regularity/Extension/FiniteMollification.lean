import HotSpots.Regularity.Extension.WeakPartialMollification
import HotSpots.Regularity.Extension.WeakArrayRestriction

/-! Interior mollification of an entire finite weak array. Every component is
the convolution of that actual distributional derivative, including the top order. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ContDiff

namespace HotSpots.WeakArrayMollification
open Mollification
variable {d m : ℕ} {O D : Set (Space d)} {ρ : Space d → ℝ}

def scalar (hO : MeasurableSet O) (hbO : Bornology.IsBounded O)
    (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ) (f : WeakPartial.Scalar O) : WeakPartial.Scalar D :=
  (test_memLp (mollify_contDiff hO (Lp.memLp f) hρ hc) (mollify_compactSupport hbO hc f)).toLp
    (mollify O ρ f)

theorem scalar_ae (hO : MeasurableSet O) (hbO : Bornology.IsBounded O)
    (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ) (f : WeakPartial.Scalar O) :
    scalar (D := D) hO hbO hρ hc f =ᵐ[volume.restrict D] mollify O ρ f :=
  (test_memLp (mollify_contDiff hO (Lp.memLp f) hρ hc) (mollify_compactSupport hbO hc f)).coeFn_toLp

def ambient (hO : MeasurableSet O) (hbO : Bornology.IsBounded O)
    (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ) (u : WeakArray.graph O m) : WeakArray.Ambient D m :=
  WithLp.toLp 2 (fun w => scalar hO hbO hρ hc (u.val w))

theorem ambient_mem (hO : MeasurableSet O) (hbO : Bornology.IsBounded O) (hD : MeasurableSet D)
    (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ)
    (hs : ∀ x ∈ D, tsupport (fun y => ρ (x - y)) ⊆ O) (u : WeakArray.graph O m) :
    ambient hO hbO hρ hc u ∈ WeakArray.graph D m := by
  apply (WeakArray.mem_graph_iff _).mpr
  intro w hw a
  exact (Mollification.weakPartial hO hbO hD (WeakArray.weakPartial u w hw a) hρ hc hs).congr
    (scalar_ae hO hbO hρ hc (u.val w)).symm
    (scalar_ae hO hbO hρ hc (u.val (WeakArray.prepend a w hw))).symm

def onArray (hO : MeasurableSet O) (hbO : Bornology.IsBounded O) (hD : MeasurableSet D)
    (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ)
    (hs : ∀ x ∈ D, tsupport (fun y => ρ (x - y)) ⊆ O) (u : WeakArray.graph O m) : WeakArray.graph D m :=
  ⟨ambient hO hbO hρ hc u, ambient_mem hO hbO hD hρ hc hs u⟩

theorem onArray_component_ae (hO : MeasurableSet O) (hbO : Bornology.IsBounded O) (hD : MeasurableSet D)
    (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ)
    (hs : ∀ x ∈ D, tsupport (fun y => ρ (x - y)) ⊆ O) (u : WeakArray.graph O m) (w : WeakArray.Word d m) :
    (onArray hO hbO hD hρ hc hs u).val w =ᵐ[volume.restrict D] mollify O ρ (u.val w) :=
  scalar_ae hO hbO hρ hc (u.val w)

end HotSpots.WeakArrayMollification
