import HotSpots.Wings.SpectralLimit.FormRayleighEquality
import HotSpots.Core.SpectralGap.CoreSpectralDischarge

/-! Core Rayleigh equality and the two unit vectors in a simple actual eigenspace. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Metric
open scoped NNReal Topology ContDiff

namespace HotSpots.Variational

variable {V H : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

theorem unit_eigen_eq_or_neg (J : V →L[ℝ] H) {μ : ℝ} {u v : V}
    (hdim : Module.finrank ℝ (formEigenspace J μ) = 1)
    (hu : IsEigenfunction J μ u) (hv : IsEigenfunction J μ v)
    (hnu : ‖J u‖ = 1) (hnv : ‖J v‖ = 1) : v = u ∨ v = -u := by
  let u' : formEigenspace J μ := ⟨u, (mem_formEigenspace J μ u).mpr hu.2⟩
  let v' : formEigenspace J μ := ⟨v, (mem_formEigenspace J μ v).mpr hv.2⟩
  have hu' : u' ≠ 0 := by
    intro h
    have hz : u = 0 := congrArg Subtype.val h
    exact hu.1 (by rw [hz, map_zero])
  obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_eq_one hdim hu' v'
  have heq : c • u = v := congrArg Subtype.val hc
  have hn := congrArg (fun x : V => ‖J x‖) heq
  rw [map_smul, norm_smul, hnu, hnv, mul_one, Real.norm_eq_abs] at hn
  rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp hn with h | h
  · exact Or.inl (by simpa only [h, one_smul] using heq.symm)
  · exact Or.inr (by simpa only [h, neg_one_smul] using heq.symm)

end HotSpots.Variational

namespace HotSpots.Wing
open WeightedSobolev

variable {n : ℕ} (V : Weight (CorePotential.core n)) (hn : 0 < n)

def coreSpectrum := convexSpectrum V (Nat.succ_pos n) (Cylinder.slab_open isOpen_ball)
  (Cylinder.slab_bounded isBounded_ball) (Cylinder.slab_convex (convex_ball 0 _))
  (Cylinder.slab_nonempty (by norm_num : (-4 : ℝ) < 4) (nonempty_ball.mpr (CoreMarginal.radius_pos hn)))

def coreFirst : ℝ := Variational.formValue (scalarMap V) (coreSpectrum V hn) 1

theorem coreSpectrum_zero : Variational.formValue (scalarMap V) (coreSpectrum V hn) 0 = 0 :=
  convexSpectrum_zero V (Nat.succ_pos n) (Cylinder.slab_open isOpen_ball)
    (Cylinder.slab_bounded isBounded_ball) (Cylinder.slab_convex (convex_ball 0 _))
    (Cylinder.slab_nonempty (by norm_num : (-4 : ℝ) < 4) (nonempty_ball.mpr (CoreMarginal.radius_pos hn)))

theorem core_first_energy {u : graph V} (hm : (∫ z, scalarMap V u z ∂V.measure) = 0) :
    coreFirst V hn * ‖scalarMap V u‖ ^ 2 ≤ energy V u u :=
  first_energy_of_integral_zero V (Cylinder.slab_open isOpen_ball)
    (Cylinder.slab_convex (convex_ball 0 _)).isPreconnected (coreSpectrum V hn) (coreSpectrum_zero V hn) u hm

theorem core_rayleigh_equality {u : graph V} (hu : scalarMap V u ≠ 0)
    (hm : (∫ z, scalarMap V u z ∂V.measure) = 0)
    (heq : energy V u u = coreFirst V hn * ‖scalarMap V u‖ ^ 2) :
    IsFormEigenfunction V (coreFirst V hn) u :=
  first_rayleigh_equality_eigen V (Cylinder.slab_open isOpen_ball)
    (Cylinder.slab_convex (convex_ball 0 _)).isPreconnected (coreSpectrum V hn) (coreSpectrum_zero V hn) hu hm heq

end HotSpots.Wing
