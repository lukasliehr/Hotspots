import HotSpots.Heat.Comparison.SpectralForcingContinuity

/-! Duhamel and integrable forcing for the constructed nonnegative form
operator. Testing against its actual form vectors identifies every coefficient. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology NNReal
namespace HotSpots.Variational
variable {V H : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  (J : V →L[ℝ] H) (s : CompactSpectrum.OrderedData (resolvent J)) (hJ : ‖J‖ ≤ 1)

theorem energy_formVector (u : V) (i : ℕ) :
    energy J u (formVector J s i) = formValue J s i * inner ℝ (J u) (s.basis i) := by
  have h := (formVector_eigen J s i).2 u
  rw [energy_comm, formVector_scalar, real_inner_comm (J u) (s.basis i)] at h
  exact h

theorem time_dependent_duhamel (u : ℝ → V) (F : ℝ → H) {T : ℝ} (hT : 0 ≤ T)
    (hF : IntervalIntegrable F volume 0 T)
    (hu : ∀ v : V, AbsolutelyContinuousOnInterval (fun r => inner ℝ (J (u r)) (J v)) 0 T)
    (hweak : ∀ v : V, ∀ᵐ r ∂volume, r ∈ uIcc 0 T →
      HasDerivAt (fun t => inner ℝ (J (u t)) (J v))
        (inner ℝ (F r) (J v) - energy J (u r) v) r) :
    J (u T) = heatOperator J s hJ T.toNNReal (J (u 0)) +
      ∫ r in (0 : ℝ)..T, heatOperator J s hJ (T - r).toNNReal (F r) := by
  apply Spectral.time_dependent_duhamel s.basis (formValue J s) (formValue_nonneg J s hJ) hT hF
  · intro i
    simpa only [formVector_scalar] using hu (formVector J s i)
  · intro i
    filter_upwards [hweak (formVector J s i)] with r hr hmem
    simpa only [formVector_scalar, energy_formVector] using hr hmem

theorem forcing_exists (u₀ : H) (F : ℝ → H) {T : ℝ} (hT : 0 ≤ T)
    (hF : IntervalIntegrable F volume 0 T) :
    ∃ u : ℝ → H,
      u 0 = u₀ ∧ ContinuousOn u (Icc 0 T) ∧
      (∀ i, AbsolutelyContinuousOnInterval (fun r => inner ℝ (u r) (s.basis i)) 0 T) ∧
      (∀ i, ∀ᵐ r ∂volume, r ∈ uIcc 0 T → HasDerivAt (fun t => inner ℝ (u t) (s.basis i))
        (inner ℝ (F r) (s.basis i) - formValue J s i * inner ℝ (u r) (s.basis i)) r) ∧
      (∀ t ∈ Icc 0 T, u t = heatOperator J s hJ t.toNNReal u₀ +
        ∫ r in (0 : ℝ)..t, heatOperator J s hJ (t - r).toNNReal (F r)) := by
  let u := Spectral.forcedEvolution s.basis (formValue J s) (formValue_nonneg J s hJ) u₀ F
  refine ⟨u, Spectral.forcedEvolution_initial _ _ _ _ _,
    Spectral.forcedEvolution_continuousOn _ _ _ _ hF,
    Spectral.forcedEvolution_coefficient_ac _ _ _ _ hT hF,
    Spectral.forcedEvolution_coefficient_ode _ _ _ _ hT hF, ?_⟩
  intro t _
  rfl

end HotSpots.Variational
