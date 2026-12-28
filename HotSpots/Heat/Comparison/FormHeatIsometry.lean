import HotSpots.Heat.Semigroup.FormEulerLimit

/-! Isometries of the actual form inclusion intertwine its constructed
resolvents and heat. This is the symmetry step needed for radial heat. -/

noncomputable section
set_option autoImplicit false
open Filter
open scoped Topology NNReal

namespace HotSpots.Variational
variable {V H : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  (J : V →L[ℝ] H) (hJ : ‖J‖ ≤ 1)
  (P : V →ₗᵢ[ℝ] V) (A : H →ₗᵢ[ℝ] H)
  (hP : Function.Surjective P) (hcompat : ∀ u, J (P u) = A (J u))

include hcompat

theorem energy_isometry (u v : V) : energy J (P u) (P v) = energy J u v := by
  rw [energy, energy, hcompat, hcompat, P.inner_map_map, A.inner_map_map]

include hP

theorem stepLift_isometry (s : ℝ) (hs : 0 < s) (f : H) :
    stepLift J hJ s hs (A f) = P (stepLift J hJ s hs f) := by
  symm
  apply stepLift_unique
  intro v
  obtain ⟨w, rfl⟩ := hP v
  rw [energy_isometry J P A hcompat, hcompat, hcompat, A.inner_map_map, A.inner_map_map]
  exact stepLift_variational J hJ s hs f w

theorem stepResolvent_isometry (s : ℝ) (hs : 0 < s) (f : H) :
    stepResolvent J hJ s hs (A f) = A (stepResolvent J hJ s hs f) := by
  change J (stepLift J hJ s hs (A f)) = A (J (stepLift J hJ s hs f))
  rw [stepLift_isometry J hJ P A hP hcompat, hcompat]

theorem stepResolvent_iterate_isometry (s : ℝ) (hs : 0 < s) (k : ℕ) (f : H) :
    (stepResolvent J hJ s hs)^[k] (A f) = A ((stepResolvent J hJ s hs)^[k] f) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      stepResolvent_isometry J hJ P A hP hcompat]

theorem heatOperator_isometry (s : CompactSpectrum.OrderedData (resolvent J))
    (t : ℝ≥0) (f : H) :
    heatOperator J s hJ t (A f) = A (heatOperator J s hJ t f) := by
  rcases eq_or_lt_of_le (show (0 : ℝ≥0) ≤ t from bot_le) with ht | ht
  · subst t
    rw [heatOperator_zero]
    rfl
  have hleft := eulerApprox_tendsto J s hJ t ht (A f)
  have hright := A.continuous.continuousAt.tendsto.comp (eulerApprox_tendsto J s hJ t ht f)
  apply tendsto_nhds_unique hleft
  convert hright using 1
  funext k
  exact stepResolvent_iterate_isometry J hJ P A hP hcompat _ _ _ f

end HotSpots.Variational
