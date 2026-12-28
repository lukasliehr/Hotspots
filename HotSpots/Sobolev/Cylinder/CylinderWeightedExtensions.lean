import HotSpots.Sobolev.Cylinder.CylinderParityEquivalences
import HotSpots.Spectrum.Forms.CylinderMixedSpace
import HotSpots.Sobolev.Cylinder.WeightedGraphIdentities

/-! Actual weighted half extensions, including identification of the
existing mixed form space with the unweighted zero-trace graph. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.Cylinder

open WeightedSobolev

variable {n : ℕ} {A : ℝ} {B : Set (Space n)} (hA : 0 < A) (ho : IsOpen B)
  (hb : Bornology.IsBounded B) (hc : Convex ℝ B) (hn : B.Nonempty)
  (V : Weight (domain A B))

theorem mixed_toBase_mem (u : graph V) (hu : u ∈ mixedSpace hA ho hb hc hn V) :
    toBaseGraph V u ∈ halfZeroTrace hA ho hb hc hn := by
  apply (mem_halfZeroTrace hA ho hb hc hn _).mpr
  have he : weightedTrace hA ho hb hc hn V false u =
      trace hA ho hb hc hn false (toBaseGraph V u) := rfl
  exact he.symm.trans ((mem_mixedSpace hA ho hb hc hn V u).mp hu)

def mixedToBase : mixedSpace hA ho hb hc hn V →L[ℝ] halfZeroTrace hA ho hb hc hn :=
  ((toBaseGraph V).comp (mixedSpace hA ho hb hc hn V).subtypeL).codRestrict _ (fun u => mixed_toBase_mem hA ho hb hc hn V u.val u.property)

def mixedFromBase : halfZeroTrace hA ho hb hc hn →L[ℝ] mixedSpace hA ho hb hc hn V :=
  ((fromBaseGraph V).comp (halfZeroTrace hA ho hb hc hn).subtypeL).codRestrict _ (fun u => by
    change trace hA ho hb hc hn false (toBaseGraph V (fromBaseGraph V u.val)) = 0
    rw [toBase_fromBase]
    exact u.property)

def mixedBaseEquiv : mixedSpace hA ho hb hc hn V ≃L[ℝ] halfZeroTrace hA ho hb hc hn where
  toFun := mixedToBase hA ho hb hc hn V
  invFun := mixedFromBase hA ho hb hc hn V
  map_add' := (mixedToBase hA ho hb hc hn V).map_add
  map_smul' := (mixedToBase hA ho hb hc hn V).map_smul
  left_inv u := Subtype.ext (fromBase_toBase V u.val)
  right_inv u := Subtype.ext (toBase_fromBase V u.val)
  continuous_toFun := (mixedToBase hA ho hb hc hn V).continuous
  continuous_invFun := (mixedFromBase hA ho hb hc hn V).continuous

variable (W : Weight (slab (-A) A B))

def weightedEvenExtension : graph V →L[ℝ] graph W :=
  (fromBaseGraph W).comp ((evenExtension hA ho hb hc hn).comp (toBaseGraph V))

def weightedOddExtension : mixedSpace hA ho hb hc hn V →L[ℝ] graph W :=
  (fromBaseGraph W).comp ((oddExtension hA ho hb hc hn).comp (mixedToBase hA ho hb hc hn V))

def weightedRestrictPositive : graph W →L[ℝ] graph V :=
  (fromBaseGraph V).comp ((restrictPositive hA).comp (toBaseGraph W))

theorem weightedEvenExtension_toBase (u : graph V) :
    toBaseGraph W (weightedEvenExtension hA ho hb hc hn V W u) =
      evenExtension hA ho hb hc hn (toBaseGraph V u) := toBase_fromBase W _

theorem weightedOddExtension_toBase (u : mixedSpace hA ho hb hc hn V) :
    toBaseGraph W (weightedOddExtension hA ho hb hc hn V W u) =
      oddExtension hA ho hb hc hn (mixedToBase hA ho hb hc hn V u) := toBase_fromBase W _

theorem weightedRestrictPositive_toBase (u : graph W) :
    toBaseGraph V (weightedRestrictPositive hA V W u) = restrictPositive hA (toBaseGraph W u) :=
  toBase_fromBase V _

theorem weightedRestrict_evenExtension (u : graph V) :
    weightedRestrictPositive hA V W (weightedEvenExtension hA ho hb hc hn V W u) = u := by
  change fromBaseGraph V (restrictPositive hA
    (toBaseGraph W (weightedEvenExtension hA ho hb hc hn V W u))) = u
  rw [weightedEvenExtension_toBase]
  exact (congrArg (fromBaseGraph V) (restrict_evenExtension hA ho hb hc hn (toBaseGraph V u))).trans
    (fromBase_toBase V u)

theorem weightedRestrict_oddExtension (u : mixedSpace hA ho hb hc hn V) :
    weightedRestrictPositive hA V W (weightedOddExtension hA ho hb hc hn V W u) = u.val := by
  change fromBaseGraph V (restrictPositive hA
    (toBaseGraph W (weightedOddExtension hA ho hb hc hn V W u))) = u.val
  rw [weightedOddExtension_toBase]
  exact (congrArg (fromBaseGraph V)
    (restrict_oddExtension hA ho hb hc hn (mixedToBase hA ho hb hc hn V u))).trans (fromBase_toBase V u.val)

theorem weightedEvenExtension_injective : Function.Injective (weightedEvenExtension hA ho hb hc hn V W) :=
  Function.LeftInverse.injective (weightedRestrict_evenExtension hA ho hb hc hn V W)

theorem weightedOddExtension_injective : Function.Injective (weightedOddExtension hA ho hb hc hn V W) := by
  intro u v he
  apply Subtype.ext
  exact (weightedRestrict_oddExtension hA ho hb hc hn V W u).symm.trans
    ((congrArg (weightedRestrictPositive hA V W) he).trans (weightedRestrict_oddExtension hA ho hb hc hn V W v))

end HotSpots.Cylinder
