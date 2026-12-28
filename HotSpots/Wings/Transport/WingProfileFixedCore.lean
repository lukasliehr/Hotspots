import HotSpots.Wings.Transport.OrientedWingProfile

/-! Keep the same actual normalized core representative as the wing length
varies. This makes its Lipschitz constant independent of that length. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open MeasureTheory Set Filter Metric
open scoped Topology NNReal

namespace HotSpots.Wing
open WeightedSobolev Cylinder WeakTransport

theorem maxOn_eq_of_eqOn {d : ℕ} {S : Set (Space d)}
    {f g : Space d → ℝ} (h : EqOn f g S) : maxOn S f = maxOn S g := by
  unfold maxOn
  congr 1
  exact Set.image_congr h

theorem HasProfile.congr_core {n : ℕ} (hn : 0 < n) {m c : ℝ} (hm : 0 < m)
    {B : ℝ≥0}
    (hb : LipschitzOnWith B
      (fun y : Space n => (radial c m y)⁻¹ • gradient (excessSum c) y)
      (closedBall 0 (2 * Real.sqrt n)))
    (hrad : ∀ y ∈ closedBall (0 : Space n) (2 * Real.sqrt n),
      0 ≤ inner ℝ y ((radial c m y)⁻¹ • gradient (excessSum c) y))
    {core1 core2 F : Space (n + 1) → ℝ}
    (heq : EqOn core1 core2 (closure (CorePotential.core n)))
    (hF : HasProfile m core1
      (fun z y => core1 (point n (4,
        (characteristicFlow (R := ⟨2 * Real.sqrt n, by positivity⟩) hb m (length m)).toFun
          (characteristicTime m z) y))) F) :
    HasProfile m core2
      (fun z y => core2 (point n (4,
        (characteristicFlow (R := ⟨2 * Real.sqrt n, by positivity⟩) hb m (length m)).toFun
          (characteristicTime m z) y))) F := by
  refine ⟨hF.core_eq.trans heq, hF.odd, ?_⟩
  intro z hz y hy
  rw [hF.right_eq z hz y hy]
  apply heq
  apply core_point_mem_closure hn (by norm_num)
  exact ballBackwardFlow_maps_closedBall (R := ⟨2 * Real.sqrt n, by positivity⟩)
    (CoreMarginal.radius_pos hn) hb hrad
    (characteristicTime_nonneg m (length m))
    ⟨characteristicTime_nonneg m z, characteristicTime_le hz⟩ hy

theorem oriented_profile_fixed_core
    {n : ℕ} {c m : ℝ} (hc : 0 ≤ c) (hm : 0 < m)
    (hM : ∀ y : Space n, ‖y‖ ≤ 3 * Real.sqrt n → 4 * excessSum c y ≤ m ^ 2)
    (hn : 0 < n) {E : Space (n + 1) → ℝ} {K : ℝ≥0} (hE : LipschitzWith K E)
    (he : ∀ z, E (reflection n z) = E z) (hV : ConvexOn ℝ univ E)
    {B : ℝ≥0}
    (hb : LipschitzOnWith B
      (fun y : Space n => (radial c m y)⁻¹ • gradient (excessSum c) y)
      (closedBall 0 (2 * Real.sqrt n)))
    (hrad : ∀ y ∈ closedBall (0 : Space n) (2 * Real.sqrt n),
      0 ≤ inner ℝ y ((radial c m y)⁻¹ • gradient (excessSum c) y))
    {V : Weight (CorePotential.core n)} {u : graph V}
    (F : ∀ ell : ℝ, graph (weight hc hm hM hn hE ell))
    (hO : OrientedLimit hc hm hM hn hE he V u F)
    {lambda0 : ℝ} (hLambda : Tendsto (firstValue hc hm hM hn hE) atTop (𝓝 lambda0))
    {core0 : Space (n + 1) → ℝ}
    (hcont0 : ContinuousOn core0 (closure (CorePotential.core n)))
    (hrep0 : scalarMap V u =ᵐ[V.measure] core0) :
    ∃ (f : ℝ → Space (n + 1) → ℝ) (phi : Space (n + 1) → ℝ) (L : ℝ≥0),
      let M := fun ell => maxOn (closure (domain n m)) (fun x => |f ell x|)
      let M0 := maxOn (closure (CorePotential.core n)) (fun x => |core0 x|)
      0 < M0 ∧ LipschitzOnWith L phi (closure (domain n m)) ∧
      HasProfile m (fun x => core0 x / M0)
        (fun z y => core0 (point n (4,
          (characteristicFlow (R := ⟨2 * Real.sqrt n, by positivity⟩) hb m (length m)).toFun
            (characteristicTime m z) y)) / M0) phi ∧
      TendstoUniformlyOn (fun ell x => f ell x / M ell) phi atTop (closure (domain n m)) ∧
      (∀ᶠ ell : ℝ in atTop,
        Module.finrank ℝ (Variational.formEigenspace
          (scalarMap (weight hc hm hM hn hE ell)) (firstValue hc hm hM hn hE ell)) = 1 ∧
        0 < M ell ∧ ContinuousOn (f ell) (closure (domain n m)) ∧
        scalarMap (weight hc hm hM hn hE ell) (F ell)
          =ᵐ[(weight hc hm hM hn hE ell).measure] f ell ∧
        maxOn (closure (domain n m)) (fun x => f ell x / M ell) = 1 ∧
        (∀ x ∈ closure (domain n m), f ell (reflection n x) = -f ell x) ∧
        (∀ x ∈ Cylinder.domain (4 + length m) (ball (0 : Space n) (2 * Real.sqrt n)),
          0 < f ell x)) := by
  obtain ⟨f, core, phi, L, hM0, hcont, hrep, hLip, hprofile, hlim, hdata⟩ :=
    oriented_family_uniform_profile hc hm hM hn hE he hV hb hrad F hO hLambda
  have heq : EqOn core core0 (closure (CorePotential.core n)) :=
    DomainBasics.continuous_representatives_agree (slab_open isOpen_ball)
      hcont hcont0 (V.ae_iff.mp (hrep.symm.trans hrep0))
  have hmax : maxOn (closure (CorePotential.core n)) (fun x => |core x|) =
      maxOn (closure (CorePotential.core n)) (fun x => |core0 x|) :=
    maxOn_eq_of_eqOn (fun x hx => congrArg abs (heq hx))
  have hnorm : EqOn
      (fun x => core x / maxOn (closure (CorePotential.core n)) (fun x => |core x|))
      (fun x => core0 x / maxOn (closure (CorePotential.core n)) (fun x => |core0 x|))
      (closure (CorePotential.core n)) := by
    intro x hx
    dsimp only
    rw [heq hx, hmax]
  exact ⟨f, phi, L, hmax ▸ hM0, hLip,
    hprofile.congr_core hn hm hb hrad hnorm, hlim, hdata⟩

end HotSpots.Wing
