import HotSpots.Wings.Transport.WingProfileFixedCore
import HotSpots.Wings.Transport.WingProfileClipping
import HotSpots.Wings.Transport.WingProfileHeat

/-! Assemble the actual normalized wing profile, both clipping estimates,
and the fixed-domain ordinary heat limit for one fixed core. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
open MeasureTheory Set Filter Metric
open scoped Topology NNReal

namespace HotSpots.Wing
open WeightedSobolev Cylinder WeakTransport

theorem domain_isBoundedConvex {n : ℕ} (hn : 0 < n) {m : ℝ} (hm : 0 < m) :
    IsBoundedConvexDomain (domain n m) :=
  ⟨domain_nonempty hn hm, domain_open n m, domain_bounded n m, slab_convex (convex_ball _ _)⟩

variable {n : ℕ} {c m Q : ℝ≥0} (hn : 0 < n) (hm : 0 < (m : ℝ))
  [CompactSpace (closure (domain n m))]

local notation "H" => continuousNeumannHeat (OrdinaryNeumann.weight (domain n m))
  (Nat.succ_pos n) (domain_open n m) (domain_bounded n m)
  (slab_convex (convex_ball _ _)) (domain_nonempty hn hm)
  (OrdinaryNeumann.zero_lipschitz (domain n m))
  (OrdinaryNeumann.zero_convex (domain_isBoundedConvex hn hm))
  (OrdinaryNeumann.zero_density (domain n m))

theorem actual_fixed_core_wing_profile
    (hlarge : 4 * (c : ℝ) * (2 * Real.sqrt n) ^ 2 ≤ (m : ℝ) ^ 2)
    (hM : ∀ y : Space n, ‖y‖ ≤ 3 * Real.sqrt n → 4 * excessSum (c : ℝ) y ≤ (m : ℝ) ^ 2)
    {E : Space (n + 1) → ℝ} {K : ℝ≥0} (hE : LipschitzWith K E)
    (he : ∀ z, E (reflection n z) = E z) (hV : ConvexOn ℝ univ E)
    {V : Weight (CorePotential.core n)} {u : graph V}
    (F : ∀ ell : ℝ, graph (weight c.coe_nonneg hm hM hn hE ell))
    (hO : OrientedLimit c.coe_nonneg hm hM hn hE he V u F)
    {lambda0 : ℝ}
    (hLambda : Tendsto (firstValue c.coe_nonneg hm hM hn hE) atTop (𝓝 lambda0))
    {core0 : Space (n + 1) → ℝ}
    (hcont0 : ContinuousOn core0 (closure (CorePotential.core n)))
    (hrep0 : scalarMap V u =ᵐ[V.measure] core0)
    (hq : LipschitzOnWith Q
      (fun y => core0 (point n (4, y)) /
        maxOn (closure (CorePotential.core n)) (fun x => |core0 x|))
      (closedBall (0 : Space n) (2 * Real.sqrt n))) :
    let M0 := maxOn (closure (CorePotential.core n)) (fun x => |core0 x|)
    let core := fun x => core0 x / M0
    let hb := wingField_lipschitzOn_uniform (R := ⟨2 * Real.sqrt n, by positivity⟩) hn hm hlarge
    let right := fun z y => core (point n (4,
      (characteristicFlow hb (m : ℝ) (length m)).toFun (characteristicTime m z) y))
    let approx := fun z y => core (point n (4,
      Clipping.vector (Real.exp (-2 * (c : ℝ) * characteristicTime m z)) y))
    let err := (Q : ℝ) * (8 * (c : ℝ) ^ 2 * (2 * Real.sqrt n) ^ 3 / (m : ℝ) ^ 2) *
      Real.exp (12 * (c : ℝ))
    ∃ (f : ℝ → Space (n + 1) → ℝ) (phi : Space (n + 1) → ℝ) (L : ℝ≥0),
      let M := fun ell => maxOn (closure (domain n m)) (fun x => |f ell x|)
      let normalized := fun ell x => f ell x / M ell
      0 < M0 ∧ LipschitzOnWith L phi (closure (domain n m)) ∧
      HasProfile m core right phi ∧
      TendstoUniformlyOn normalized phi atTop (closure (domain n m)) ∧
      (∀ᶠ ell : ℝ in atTop,
        Module.finrank ℝ (Variational.formEigenspace
          (scalarMap (weight c.coe_nonneg hm hM hn hE ell))
          (firstValue c.coe_nonneg hm hM hn hE ell)) = 1 ∧
        0 < M ell ∧ ContinuousOn (f ell) (closure (domain n m)) ∧
        scalarMap (weight c.coe_nonneg hm hM hn hE ell) (F ell)
          =ᵐ[(weight c.coe_nonneg hm hM hn hE ell).measure] f ell ∧
        maxOn (closure (domain n m)) (normalized ell) = 1 ∧
        (∀ x ∈ closure (domain n m), f ell (reflection n x) = -f ell x) ∧
        (∀ x ∈ Cylinder.domain (4 + length m) (ball (0 : Space n) (2 * Real.sqrt n)),
          0 < f ell x)) ∧
      (∀ z ∈ Icc 0 (length m), ∀ y ∈ closedBall (0 : Space n) (2 * Real.sqrt n),
        |phi (point n (4 + z, y)) - approx z y| ≤ err ∧
        abs (|phi (point n (-4 - z, y))| - |approx z y|) ≤ err) ∧
      ∀ T : ℝ≥0, TendstoUniformlyOn
        (fun ell (t : ℝ≥0) => Real.exp (firstValue c.coe_nonneg hm hM hn hE ell * (t : ℝ)) •
          H t (continuousRestriction (closure (domain n m)) (normalized ell)))
        (fun t : ℝ≥0 => Real.exp (lambda0 * (t : ℝ)) •
          H t (continuousRestriction (closure (domain n m)) phi)) atTop (Icc 0 T) := by
  dsimp only
  let R : ℝ≥0 := ⟨2 * Real.sqrt n, by positivity⟩
  let hb := wingField_lipschitzOn_uniform (R := R) hn hm hlarge
  have hrad : ∀ y ∈ closedBall (0 : Space n) (2 * Real.sqrt n),
      0 ≤ inner ℝ y ((radial (c : ℝ) (m : ℝ) y)⁻¹ • gradient (excessSum (c : ℝ)) y) := by
    intro y hy
    rw [real_inner_smul_right]
    apply mul_nonneg _ (gradient_excessSum_radial_nonneg hn c.coe_nonneg y)
    apply inv_nonneg.mpr
    exact le_trans (by norm_num) (radial_bounds_on_closedBall hn c.coe_nonneg hm hlarge hy).1
  obtain ⟨f, phi, L, hM0, hLip, hprofile, hlim, hdata⟩ :=
    oriented_profile_fixed_core c.coe_nonneg hm hM hn hE he hV hb hrad F hO hLambda hcont0 hrep0
  have hpos := profile_clipping_error hn hm hlarge hb hq hprofile
  have hneg := negative_profile_error_of_positive hn hm hprofile hpos
  refine ⟨f, phi, L, hM0, hLip, hprofile, hlim, hdata, ?_, ?_⟩
  · intro z hz y hy
    exact ⟨hpos z hz y hy, hneg z hz y hy⟩
  · intro T
    apply OrdinaryNeumann.profile_heat_transfer (Nat.succ_pos n)
      (domain_isBoundedConvex hn hm) hLambda _ hLip.continuousOn hlim T
    filter_upwards [hdata] with ell hell
    exact hell.2.2.1.div_const _

end HotSpots.Wing
