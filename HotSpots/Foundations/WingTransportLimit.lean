import HotSpots.Foundations.TransportLimit
import HotSpots.Foundations.WingRadialData
import HotSpots.Foundations.CylinderTransverseDerivative

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter Metric
open scoped ContDiff Topology
namespace HotSpots.Wing

def rightStiffPotential (n : ℕ) (c m : ℝ) (q : Space (n + 1)) : ℝ :=
  ((1 / 2 : ℝ) * (Cylinder.axial n q - 4) ^ 2) *
    (radial c m (Cylinder.transverse n q))⁻¹

theorem rightStiffPotential_contDiffOn {n : ℕ} {c m : ℝ}
    {D : Set (Space (n + 1))}
    (hr : ∀ q ∈ D, radial c m (Cylinder.transverse n q) ≠ 0) :
    ContDiffOn ℝ 1 (rightStiffPotential n c m) D := by
  unfold rightStiffPotential
  have hax : ContDiff ℝ 1 (fun q : Space (n + 1) => Cylinder.axial n q) :=
    (Cylinder.axial n).contDiff
  have hrad : ContDiff ℝ 1
      (fun q : Space (n + 1) => radial c m (Cylinder.transverse n q)) :=
    (radial_contDiff c m).comp (Cylinder.transverse n).contDiff
  exact (contDiffOn_const.mul ((hax.contDiffOn.sub contDiffOn_const).pow 2)).mul
    (hrad.contDiffOn.inv hr)

 theorem rightStiffPotential_pairing {n : ℕ} {c m : ℝ} {q w : Space (n + 1)}
    (hr : radial c m (Cylinder.transverse n q) ≠ 0) :
    inner ℝ (gradient (rightStiffPotential n c m) q) w =
      ((Cylinder.axial n q - 4) / radial c m (Cylinder.transverse n q)) *
        (Cylinder.axial n w + ((Cylinder.axial n q - 4) / m ^ 2) *
          (inner ℝ (gradient (excessSum c) (Cylinder.transverse n q))
            (Cylinder.transverse n w) / radial c m (Cylinder.transverse n q))) := by
  let X : Space (n + 1) → ℝ := fun z => Cylinder.axial n z - 4
  let R : Space (n + 1) → ℝ := fun z => radial c m (Cylinder.transverse n z)
  let g : Space n → ℝ := excessSum c
  have hX : HasFDerivAt X (Cylinder.axial n) q := by
    exact (Cylinder.axial n).hasFDerivAt.sub_const 4
  have hg : HasFDerivAt g (fderiv ℝ g (Cylinder.transverse n q))
      (Cylinder.transverse n q) :=
    ((excessSum_contDiff c).differentiable (by norm_num)
      (Cylinder.transverse n q)).hasFDerivAt
  have hgcomp : HasFDerivAt (fun z => g (Cylinder.transverse n z))
      ((fderiv ℝ g (Cylinder.transverse n q)).comp (Cylinder.transverse n)) q :=
    hg.comp q (Cylinder.transverse n).hasFDerivAt
  have hR : HasFDerivAt R
      (-((2 / m ^ 2) • ((fderiv ℝ g (Cylinder.transverse n q)).comp
        (Cylinder.transverse n)))) q := by
    simpa only [R, radial, g, Function.comp_def] using
      (hgcomp.const_mul (2 / m ^ 2)).const_sub 1
  have hRi : HasFDerivAt (fun z => (R z)⁻¹)
      ((-ContinuousLinearMap.mulLeftRight ℝ ℝ (R q)⁻¹ (R q)⁻¹).comp
        (-((2 / m ^ 2) • ((fderiv ℝ g (Cylinder.transverse n q)).comp
          (Cylinder.transverse n))))) q :=
    (hasFDerivAt_inv' (by simpa only [R] using hr)).comp q hR
  let L : Space (n + 1) →L[ℝ] ℝ :=
    (1 / 2 * X q ^ 2) •
        (-ContinuousLinearMap.mulLeftRight ℝ ℝ (R q)⁻¹ (R q)⁻¹).comp
          (-((2 / m ^ 2) • (fderiv ℝ g (Cylinder.transverse n q)).comp
            (Cylinder.transverse n))) +
      (R q)⁻¹ • (1 / 2 : ℝ) • (2 • X q ^ (2 - 1)) • Cylinder.axial n
  have hP : HasFDerivAt
      ((fun y => (1 / 2 : ℝ) * X y ^ 2) * fun z => (R z)⁻¹) L q := by
    exact ((hX.pow 2).const_mul (1 / 2 : ℝ)).mul hRi
  have hP' : HasFDerivAt (fun z => (1 / 2 : ℝ) * X z ^ 2 * (R z)⁻¹) L q := by
    convert hP using 1
    funext z
    rfl
  rw [inner_gradient_left]
  change (fderiv ℝ (fun z => (1 / 2 : ℝ) * X z ^ 2 * (R z)⁻¹) q) w = _
  rw [hP'.fderiv]
  dsimp only [L]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.neg_apply, smul_eq_mul,
    ContinuousLinearMap.mulLeftRight_apply]
  dsimp only [X, R, g]
  rw [← inner_gradient_left]
  field_simp [hr]
  ring

theorem right_transport_equation {n : ℕ} {c m : ℝ}
    {D : Set (Space (n + 1))} {H : Space (n + 1) → Space (n + 1)}
    (hD : MeasurableSet D)
    (hz : ∀ q ∈ D, 4 < Cylinder.axial n q)
    (hr : ∀ q ∈ D, 0 < radial c m (Cylinder.transverse n q))
    (htransport : ∀ᵐ q ∂MeasureTheory.volume.restrict D,
      inner ℝ (gradient (rightStiffPotential n c m) q) (H q) = 0) :
    ∀ᵐ q ∂MeasureTheory.volume.restrict D,
      Cylinder.axial n (H q) +
        ((Cylinder.axial n q - 4) / m ^ 2) *
          (inner ℝ (gradient (excessSum c) (Cylinder.transverse n q))
            (Cylinder.transverse n (H q)) / radial c m (Cylinder.transverse n q)) = 0 := by
  filter_upwards [htransport, ae_restrict_mem hD] with q hq hqD
  have hformula := rightStiffPotential_pairing
    (q := q) (w := H q) (ne_of_gt (hr q hqD))
  rw [hformula] at hq
  exact (mul_eq_zero.mp hq).resolve_left
    (div_ne_zero (sub_ne_zero.mpr (ne_of_gt (hz q hqD)))
      (ne_of_gt (hr q hqD)))

/-- On a bounded region whose closure stays where the wing radius is
positive, the actual stiff potential and its gradient have the bounds needed
by the local weighted-test argument. -/
theorem rightStiffPotential_bounds_on {n : ℕ} {c m : ℝ}
    {D : Set (Space (n + 1))} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hr : ∀ q ∈ closure D, radial c m (Cylinder.transverse n q) ≠ 0) :
    ∃ C M : ℝ,
      (∀ᵐ q ∂volume.restrict D, ‖rightStiffPotential n c m q‖ ≤ C) ∧
      (∀ᵐ q ∂volume.restrict D,
        ‖gradient (rightStiffPotential n c m) q‖ ≤ M) := by
  let U : Set (Space (n + 1)) :=
    {q | radial c m (Cylinder.transverse n q) ≠ 0}
  have hradCont : Continuous
      (fun q : Space (n + 1) => radial c m (Cylinder.transverse n q)) :=
    (radial_contDiff c m).continuous.comp (Cylinder.transverse n).continuous
  have hUopen : IsOpen U := by
    exact isOpen_ne.preimage hradCont
  have hPsiU : ContDiffOn ℝ 1 (rightStiffPotential n c m) U :=
    rightStiffPotential_contDiffOn (fun q hq => hq)
  have hclU : closure D ⊆ U := fun q hq => hr q hq
  have hPsiCont : ContinuousOn (rightStiffPotential n c m) (closure D) :=
    hPsiU.continuousOn.mono hclU
  have hgradContU : ContinuousOn (gradient (rightStiffPotential n c m)) U := by
    exact (InnerProductSpace.toDual ℝ (Space (n + 1))).symm.continuous.comp_continuousOn
      (hPsiU.continuousOn_fderiv_of_isOpen hUopen le_rfl)
  have hgradCont : ContinuousOn (gradient (rightStiffPotential n c m)) (closure D) :=
    hgradContU.mono hclU
  obtain ⟨C, hC⟩ := hb.isCompact_closure.exists_bound_of_continuousOn hPsiCont
  obtain ⟨M, hM⟩ := hb.isCompact_closure.exists_bound_of_continuousOn hgradCont
  refine ⟨C, M, ?_, ?_⟩
  · filter_upwards [ae_restrict_mem ho.measurableSet] with q hq
    exact hC q (subset_closure hq)
  · filter_upwards [ae_restrict_mem ho.measurableSet] with q hq
    exact hM q (subset_closure hq)

/-- The actual positive-wing conclusion.  This packages the exact
`exp(ell * Psi)` cancellation, weak gradient compactness and the computed
wing gradient into the coordinate transport equation from the blueprint. -/
theorem actual_right_transport {n : ℕ} {c m : ℝ}
    {D : Set (Space (n + 1))}
    (ho : IsOpen D) (hb : Bornology.IsBounded D) (hc : Convex ℝ D)
    (hn : D.Nonempty)
    (hz : ∀ q ∈ D, 4 < Cylinder.axial n q)
    (hr : ∀ q ∈ closure D, 0 < radial c m (Cylinder.transverse n q))
    {ell lambda : ℕ → ℝ} {lambda0 : ℝ}
    (hell : Tendsto ell atTop atTop)
    (hlambda : Tendsto lambda atTop (𝓝 lambda0))
    {u : ℕ → Space (n + 1) → ℝ}
    {G : ℕ → Space (n + 1) → Space (n + 1)}
    {F : Space (n + 1) → ℝ} {H : Space (n + 1) → Space (n + 1)}
    (hu : ∀ j, HasH1Gradient D (u j) (G j))
    (hF : HasH1Gradient D F H)
    (huniform : TendstoUniformlyOn u F atTop D)
    (hGbound : ∃ A : ℝ, ∀ j, ‖(hu j).2.1.toLp (G j)‖ ≤ A)
    (heigen : ∀ j, ∀ (v : Space (n + 1) → ℝ)
      (Q : Space (n + 1) → Space (n + 1)),
      HasH1Gradient D v Q →
      (∫ q in D, Real.exp (-ell j * rightStiffPotential n c m q) *
        inner ℝ (G j q) (Q q)) =
        lambda j * ∫ q in D,
          Real.exp (-ell j * rightStiffPotential n c m q) * u j q * v q) :
    ∀ᵐ q ∂volume.restrict D,
      Cylinder.axial n (H q) +
        ((Cylinder.axial n q - 4) / m ^ 2) *
          (inner ℝ (gradient (excessSum c) (Cylinder.transverse n q))
            (Cylinder.transverse n (H q)) /
              radial c m (Cylinder.transverse n q)) = 0 := by
  obtain ⟨C, M, hPsib, hgradPsib⟩ :=
    rightStiffPotential_bounds_on ho hb
      (fun q hq => ne_of_gt (hr q hq))
  have hPsi : ContDiffOn ℝ 1 (rightStiffPotential n c m) D :=
    rightStiffPotential_contDiffOn
      (fun q hq => ne_of_gt (hr q (subset_closure hq)))
  have htransport := WeakTransport.transport_of_stiff_weak_equations_c1
    (Nat.succ_pos n) ho hb hc hn hPsi hPsib hgradPsib hell hlambda
    hu hF huniform hGbound heigen
  exact right_transport_equation ho.measurableSet hz
    (fun q hq => hr q (subset_closure hq)) htransport

/-- The actual positive-wing transport conclusion when a surrounding-domain
eigen-equation has already been reduced to the compactly supported local
cancellation identity. -/
theorem actual_right_transport_of_cancellations {n : ℕ} {c m : ℝ}
    {D : Set (Space (n + 1))}
    (ho : IsOpen D) (hb : Bornology.IsBounded D) (hc : Convex ℝ D)
    (hn : D.Nonempty)
    (hz : ∀ q ∈ D, 4 < Cylinder.axial n q)
    (hr : ∀ q ∈ closure D, 0 < radial c m (Cylinder.transverse n q))
    {ell lambda : ℕ → ℝ} {lambda0 : ℝ}
    (hell : Tendsto ell atTop atTop)
    (hlambda : Tendsto lambda atTop (𝓝 lambda0))
    {u : ℕ → Space (n + 1) → ℝ}
    {G : ℕ → Space (n + 1) → Space (n + 1)}
    {F : Space (n + 1) → ℝ} {H : Space (n + 1) → Space (n + 1)}
    (hu : ∀ j, HasH1Gradient D (u j) (G j))
    (hF : HasH1Gradient D F H)
    (huniform : TendstoUniformlyOn u F atTop D)
    (hGbound : ∃ A : ℝ, ∀ j, ‖(hu j).2.1.toLp (G j)‖ ≤ A)
    (hcancel : ∀ j (eta : Space (n + 1) → ℝ), ContDiff ℝ ∞ eta →
      HasCompactSupport eta → tsupport eta ⊆ D →
      (∫ q in D, inner ℝ (G j q) (gradient eta q)) +
          ell j * ∫ q in D, eta q *
            inner ℝ (G j q) (gradient (rightStiffPotential n c m) q) =
        lambda j * ∫ q in D, u j q * eta q) :
    ∀ᵐ q ∂volume.restrict D,
      Cylinder.axial n (H q) +
        ((Cylinder.axial n q - 4) / m ^ 2) *
          (inner ℝ (gradient (excessSum c) (Cylinder.transverse n q))
            (Cylinder.transverse n (H q)) /
              radial c m (Cylinder.transverse n q)) = 0 := by
  obtain ⟨C, M, hPsib, hgradPsib⟩ :=
    rightStiffPotential_bounds_on ho hb
      (fun q hq => ne_of_gt (hr q hq))
  have hPsi : ContDiffOn ℝ 1 (rightStiffPotential n c m) D :=
    rightStiffPotential_contDiffOn
      (fun q hq => ne_of_gt (hr q (subset_closure hq)))
  have htransport := WeakTransport.transport_of_stiff_cancellations_c1
    (Nat.succ_pos n) ho hb hc hn hPsi hPsib hgradPsib hell hlambda
    hu hF huniform hGbound hcancel
  exact right_transport_equation ho.measurableSet hz
    (fun q hq => hr q (subset_closure hq)) htransport

/-- The actual positive-wing transport conclusion from compactly supported
local weighted equations, as obtained from the original full-domain problem. -/
theorem actual_right_transport_of_compact_equations {n : ℕ} {c m : ℝ}
    {D : Set (Space (n + 1))}
    (ho : IsOpen D) (hb : Bornology.IsBounded D) (hc : Convex ℝ D)
    (hn : D.Nonempty)
    (hz : ∀ q ∈ D, 4 < Cylinder.axial n q)
    (hr : ∀ q ∈ closure D, 0 < radial c m (Cylinder.transverse n q))
    {ell lambda : ℕ → ℝ} {lambda0 : ℝ}
    (hell : Tendsto ell atTop atTop)
    (hlambda : Tendsto lambda atTop (𝓝 lambda0))
    {u : ℕ → Space (n + 1) → ℝ}
    {G : ℕ → Space (n + 1) → Space (n + 1)}
    {F : Space (n + 1) → ℝ} {H : Space (n + 1) → Space (n + 1)}
    (hu : ∀ j, HasH1Gradient D (u j) (G j))
    (hF : HasH1Gradient D F H)
    (huniform : TendstoUniformlyOn u F atTop D)
    (hGbound : ∃ A : ℝ, ∀ j, ‖(hu j).2.1.toLp (G j)‖ ≤ A)
    (heigen : ∀ j, ∀ (v : Space (n + 1) → ℝ)
      (Q : Space (n + 1) → Space (n + 1)),
      HasH1Gradient D v Q → HasCompactSupport v → tsupport v ⊆ D →
      (∫ q in D, Real.exp (-ell j * rightStiffPotential n c m q) *
        inner ℝ (G j q) (Q q)) =
        lambda j * ∫ q in D,
          Real.exp (-ell j * rightStiffPotential n c m q) * u j q * v q) :
    ∀ᵐ q ∂volume.restrict D,
      Cylinder.axial n (H q) +
        ((Cylinder.axial n q - 4) / m ^ 2) *
          (inner ℝ (gradient (excessSum c) (Cylinder.transverse n q))
            (Cylinder.transverse n (H q)) /
              radial c m (Cylinder.transverse n q)) = 0 := by
  obtain ⟨C, M, hPsib, hgradPsib⟩ :=
    rightStiffPotential_bounds_on ho hb
      (fun q hq => ne_of_gt (hr q hq))
  have hPsi : ContDiffOn ℝ 1 (rightStiffPotential n c m) D :=
    rightStiffPotential_contDiffOn
      (fun q hq => ne_of_gt (hr q (subset_closure hq)))
  have htransport := WeakTransport.transport_of_stiff_compact_equations_c1
    (Nat.succ_pos n) ho hb hc hn hPsi hPsib hgradPsib hell hlambda
    hu hF huniform hGbound heigen
  exact right_transport_equation ho.measurableSet hz
    (fun q hq => hr q (subset_closure hq)) htransport

end HotSpots.Wing


