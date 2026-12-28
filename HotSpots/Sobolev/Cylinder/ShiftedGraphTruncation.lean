import HotSpots.Sobolev.Calculus.WeightedTruncation

/-! Shifted positive parts as actual graph elements, with the proved weak
gradient and scalar representatives. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set

namespace HotSpots.Sobolev

variable {d : ℕ} {K : Set (Space d)}
variable (ho : IsOpen K) (hb : Bornology.IsBounded K) (hc : Convex ℝ K) (hn : K.Nonempty)

def shiftedPositivePart (c : ℝ) (u : graph K) : graph K :=
  ofHasH1Gradient ((hasH1Gradient u).shifted_positive_part ho hb hc hn c)

theorem shiftedPositivePart_scalar (c : ℝ) (u : graph K) :
    scalarMap K (shiftedPositivePart ho hb hc hn c u) =ᵐ[volume.restrict K]
      fun x => max (scalarMap K u x - c) 0 :=
  scalar_ofHasH1Gradient _

theorem shiftedPositivePart_gradient (c : ℝ) (u : graph K) :
    gradientMap K (shiftedPositivePart ho hb hc hn c u) =ᵐ[volume.restrict K]
      fun x => if c < scalarMap K u x then gradientMap K u x else 0 :=
  gradient_ofHasH1Gradient _

end HotSpots.Sobolev

namespace HotSpots.WeightedSobolev

variable {d : ℕ} {K : Set (Space d)}
variable (W : Weight K) (ho : IsOpen K) (hb : Bornology.IsBounded K) (hc : Convex ℝ K) (hn : K.Nonempty)

def shiftedPositivePart (c : ℝ) (u : graph W) : graph W :=
  ofHasH1Gradient W ((hasH1Gradient W u).shifted_positive_part ho hb hc hn c)

theorem shiftedPositivePart_scalar (c : ℝ) (u : graph W) :
    scalarMap W (shiftedPositivePart W ho hb hc hn c u) =ᵐ[W.measure]
      fun x => max (scalarMap W u x - c) 0 :=
  scalar_ofHasH1Gradient W _

theorem shiftedPositivePart_gradient (c : ℝ) (u : graph W) :
    gradientMap W (shiftedPositivePart W ho hb hc hn c u) =ᵐ[W.measure]
      fun x => if c < scalarMap W u x then gradientMap W u x else 0 :=
  gradient_ofHasH1Gradient W _

end HotSpots.WeightedSobolev
