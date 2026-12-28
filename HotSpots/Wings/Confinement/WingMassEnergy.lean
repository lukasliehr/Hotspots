import HotSpots.Wings.Confinement.WingRightMass
import HotSpots.Wings.Confinement.WingMassReflection
import HotSpots.Wings.Confinement.WingOuterDomain
import HotSpots.Wings.Confinement.SlabWeightedTraceBound

/-! Both exact wing mass-and-energy estimates for the actual full graph. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter Metric
open scoped NNReal

namespace HotSpots.Wing
open Cylinder WeightedSobolev

variable {n : ℕ} {c m : ℝ} (hc : 0 ≤ c) (hm : 0 < m)
  (hM : ∀ y : Space n, ‖y‖ ≤ 3 * Real.sqrt n → 4 * excessSum c y ≤ m ^ 2)
  (hn : 0 < n) {E : Space (n + 1) → ℝ} {K : ℝ≥0} (hE : LipschitzWith K E)

def scalarMass (ell : ℝ) (F : graph (weight hc hm hM hn hE ell)) (U : Set (Space (n + 1))) : ℝ :=
  ∫ z in U, density E c m ell z * scalarMap (weight hc hm hM hn hE ell) F z ^ 2

def axialEnergyOn (ell : ℝ) (F : graph (weight hc hm hM hn hE ell)) (U : Set (Space (n + 1))) : ℝ :=
  ∫ z in U, density E c m ell z * axial n (gradientMap (weight hc hm hM hn hE ell) F z) ^ 2

def gradientEnergyOn (ell : ℝ) (F : graph (weight hc hm hM hn hE ell)) (U : Set (Space (n + 1))) : ℝ :=
  ∫ z in U, density E c m ell z * ‖gradientMap (weight hc hm hM hn hE ell) F z‖ ^ 2

def traceMass (ell : ℝ) (F : graph (weight hc hm hM hn hE ell)) : ℝ :=
  attachingMass hc hm hM hn hE ell false F + attachingMass hc hm hM hn hE ell true F

theorem scalarMass_integrable (ell : ℝ) (F : graph (weight hc hm hM hn hE ell)) :
    IntegrableOn (fun z => density E c m ell z * scalarMap (weight hc hm hM hn hE ell) F z ^ 2) (domain n m) :=
  ((weight hc hm hM hn hE ell).integrable_real_density_iff (weight_density hc hm hM hn hE ell) _).mp
    (Lp.memLp (scalarMap _ F)).integrable_sq

theorem axialEnergy_integrable (ell : ℝ) (F : graph (weight hc hm hM hn hE ell)) :
    IntegrableOn (fun z => density E c m ell z * axial n (gradientMap (weight hc hm hM hn hE ell) F z) ^ 2) (domain n m) :=
  ((weight hc hm hM hn hE ell).integrable_real_density_iff (weight_density hc hm hM hn hE ell) _).mp
    ((axial n).comp_memLp' (Lp.memLp (gradientMap _ F))).integrable_sq

theorem wing_mass_energy {ell C : ℝ} (hell : 0 < ell) (hC : 0 < C)
    (hcut : C / Real.sqrt ell < length m) (hEV : ConvexOn ℝ univ E)
    (he : ∀ z, E (reflection n z) = E z)
    (hP : ∀ z ∈ closure (CorePotential.core n), 0 ≤ E z)
    (hPure : ∀ x ∈ Icc (C / Real.sqrt ell) (length m),
      ∀ y ∈ closedBall (0 : Space n) (2 * Real.sqrt n),
        potential E c m ell (point n (4 + x, y)) = ell * x ^ 2 / (2 * radial c m y))
    (F : graph (weight hc hm hM hn hE ell)) :
    scalarMass hc hm hM hn hE ell F (outerDomain n m) ≤
      ((2 * C + 12) / Real.sqrt ell) * traceMass hc hm hM hn hE ell F +
      ((C ^ 2 + 12 * C + 2) / ell) * axialEnergyOn hc hm hM hn hE ell F (outerDomain n m) := by
  have hr := right_wing_mass hc hm hM hn hE hell hC hcut hEV he hP hPure F
  have hl := right_wing_mass hc hm hM hn hE hell hC hcut hEV he hP hPure
    (reflectGraph hc hm hM hn hE he ell F)
  rw [right_mass_reflect, attachingMass_reflect, right_axial_energy_reflect] at hl
  have hs := outerDomain_integral hm (scalarMass_integrable hc hm hM hn hE ell F)
  have hg := outerDomain_integral hm (axialEnergy_integrable hc hm hM hn hE ell F)
  change _ ≤ ((2 * C + 12) / Real.sqrt ell) *
    (attachingMass hc hm hM hn hE ell false F + attachingMass hc hm hM hn hE ell true F) + _
  exact hs.trans_le ((add_le_add hl hr).trans_eq (by
    rw [show axialEnergyOn hc hm hM hn hE ell F (outerDomain n m) = _ from hg]
    ring))

theorem core_trace_bound (ell : ℝ) {wm wp : ℝ} (hwm : 0 < wm)
    (hbounds : ∀ z ∈ closure (CorePotential.core n), wm ≤ coreDensity E z ∧ coreDensity E z ≤ wp)
    (F : graph (weight hc hm hM hn hE ell)) :
    traceMass hc hm hM hn hE ell F ≤ (wp / wm) *
      ((2 / 4 : ℝ) * (∫ z in CorePotential.core n, coreDensity E z * scalarMap (weight hc hm hM hn hE ell) F z ^ 2) +
        (8 * 4 : ℝ) * ∫ z in CorePotential.core n, coreDensity E z * axial n (gradientMap (weight hc hm hM hn hE ell) F z) ^ 2) := by
  have h := slab_weighted_trace_bound (by norm_num : (0 : ℝ) < 4) isOpen_ball isBounded_ball
    (convex_ball 0 _) (nonempty_ball.mpr (CoreMarginal.radius_pos hn))
    (Real.continuous_exp.comp hE.continuous.neg).continuousOn hwm hbounds (coreGraph hc hm hM hn hE ell F)
  have hs : (∫ z in CorePotential.core n, coreDensity E z * Sobolev.scalarMap _ (coreGraph hc hm hM hn hE ell F) z ^ 2) =
      ∫ z in CorePotential.core n, coreDensity E z * scalarMap (weight hc hm hM hn hE ell) F z ^ 2 :=
    integral_congr_ae ((coreGraph_scalar hc hm hM hn hE ell F).mono fun z hz => congrArg (fun f : ℝ => coreDensity E z * f ^ 2) hz)
  have hg : (∫ z in CorePotential.core n, coreDensity E z * axial n (Sobolev.gradientMap _ (coreGraph hc hm hM hn hE ell F) z) ^ 2) =
      ∫ z in CorePotential.core n, coreDensity E z * axial n (gradientMap (weight hc hm hM hn hE ell) F z) ^ 2 :=
    integral_congr_ae ((coreGraph_gradient hc hm hM hn hE ell F).mono fun z hz =>
      congrArg (fun g : Space (n + 1) => coreDensity E z * axial n g ^ 2) hz)
  exact h.trans_eq (congrArg₂ (fun s e : ℝ => (wp / wm) * ((2 / 4 : ℝ) * s + (8 * 4 : ℝ) * e)) hs hg)

theorem uniform_wing_mass_energy (hEV : ConvexOn ℝ univ E)
    (he : ∀ z, E (reflection n z) = E z)
    (hP : ∀ z ∈ closure (CorePotential.core n), 0 ≤ E z) :
    ∃ C : ℝ, 0 < C ∧ ∀ ell : ℝ, 0 < ell → C / Real.sqrt ell < length m →
      ∀ F : graph (weight hc hm hM hn hE ell),
        scalarMass hc hm hM hn hE ell F (outerDomain n m) ≤
          ((2 * C + 12) / Real.sqrt ell) * traceMass hc hm hM hn hE ell F +
          ((C ^ 2 + 12 * C + 2) / ell) * axialEnergyOn hc hm hM hn hE ell F (outerDomain n m) := by
  obtain ⟨C, hC, hPure⟩ := potential_pure_threshold hc hm hM hE.continuous he
  exact ⟨C, hC, fun ell hell hcut F => wing_mass_energy hc hm hM hn hE hell hC hcut hEV he hP
    (fun x hx y hy => (hPure ell hell x hx y hy).1) F⟩

end HotSpots.Wing
