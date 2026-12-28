import HotSpots.Barrel.Angular.ProductL2Average

/-! The actual Fubini average is an orthogonal projection onto functions
constant in the probability-fiber variable. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.ProductAverage

variable {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  (μ : Measure α) (ν : Measure β) [SFinite μ] [IsProbabilityMeasure ν]

def liftMap : Lp E 2 μ →L[ℝ] Lp E 2 (μ.prod ν) :=
  (Lp.compMeasurePreservingₗᵢ ℝ Prod.fst measurePreserving_fst).toContinuousLinearMap

omit [CompleteSpace E] [SFinite μ] in
theorem liftMap_ae (f : Lp E 2 μ) : liftMap μ ν f =ᵐ[μ.prod ν] (fun z => f z.1) :=
  Lp.coeFn_compMeasurePreserving f measurePreserving_fst

omit [CompleteSpace E] [SFinite μ] in
theorem liftMap_norm (f : Lp E 2 μ) : ‖liftMap μ ν f‖ = ‖f‖ :=
  Lp.norm_compMeasurePreserving f measurePreserving_fst

theorem average_lift (f : Lp E 2 μ) : averageMap μ ν (liftMap μ ν f) = f := by
  apply Lp.ext
  filter_upwards [averageMap_ae μ ν (liftMap μ ν f), average_congr μ ν (liftMap_ae μ ν f)] with x hx he
  rw [hx, he]
  simp [average]

theorem lift_average_inner (f : Lp E 2 μ) (G : Lp E 2 (μ.prod ν)) :
    inner ℝ (liftMap μ ν f) G = inner ℝ f (averageMap μ ν G) := by
  have he : (fun z => inner ℝ (liftMap μ ν f z) (G z)) =ᵐ[μ.prod ν]
      (fun z => inner ℝ (f z.1) (G z)) :=
    (liftMap_ae μ ν f).mono fun z hz => congrArg (fun v => inner ℝ v (G z)) hz
  have hi := (L2.integrable_inner (𝕜 := ℝ) (liftMap μ ν f) G).congr he
  rw [L2.inner_def, integral_congr_ae he, integral_prod _ hi, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [memLp_sections μ ν (Lp.memLp G), averageMap_ae μ ν G] with x hx ha
  rw [ha]
  exact integral_inner (hx.integrable (by norm_num)) (f x)

def projection : Lp E 2 (μ.prod ν) →L[ℝ] Lp E 2 (μ.prod ν) :=
  (liftMap μ ν).comp (averageMap μ ν)

theorem projection_apply (F : Lp E 2 (μ.prod ν)) :
    projection μ ν F = liftMap μ ν (averageMap μ ν F) := rfl

theorem projection_ae (F : Lp E 2 (μ.prod ν)) :
    projection μ ν F =ᵐ[μ.prod ν] (fun z => average ν F z.1) := by
  exact (liftMap_ae μ ν (averageMap μ ν F)).trans
    ((measurePreserving_fst (μ := μ) (ν := ν)).quasiMeasurePreserving.ae_eq (averageMap_ae μ ν F))

theorem projection_norm_le (F : Lp E 2 (μ.prod ν)) : ‖projection μ ν F‖ ≤ ‖F‖ := by
  rw [projection_apply, liftMap_norm]
  exact averageMap_norm_le μ ν F

theorem projection_idempotent (F : Lp E 2 (μ.prod ν)) :
    projection μ ν (projection μ ν F) = projection μ ν F := by
  simp only [projection_apply, average_lift]

theorem projection_orthogonal (F G : Lp E 2 (μ.prod ν)) :
    inner ℝ (projection μ ν F) (G - projection μ ν G) = 0 := by
  rw [projection_apply, lift_average_inner, map_sub, projection_apply, average_lift,
    sub_self, inner_zero_right]

theorem projection_norm_square_split (F : Lp E 2 (μ.prod ν)) :
    ‖F‖ ^ 2 = ‖projection μ ν F‖ ^ 2 + ‖F - projection μ ν F‖ ^ 2 := by
  have h := projection_orthogonal μ ν F F
  have he : projection μ ν F + (F - projection μ ν F) = F := by abel
  have hh := norm_add_sq_real (projection μ ν F) (F - projection μ ν F)
  rw [he, h, mul_zero, add_zero] at hh
  exact hh

theorem projection_fixed_iff (F : Lp E 2 (μ.prod ν)) :
    projection μ ν F = F ↔ ∃ f : Lp E 2 μ, liftMap μ ν f = F := by
  constructor
  · exact fun h => ⟨averageMap μ ν F, h⟩
  · rintro ⟨f, rfl⟩
    rw [projection_apply, average_lift]

theorem projection_fixed_iff_ae (F : Lp E 2 (μ.prod ν)) :
    projection μ ν F = F ↔ ∃ f : Lp E 2 μ, F =ᵐ[μ.prod ν] (fun z => f z.1) := by
  rw [projection_fixed_iff]
  constructor
  · rintro ⟨f, rfl⟩
    exact ⟨f, liftMap_ae μ ν f⟩
  · rintro ⟨f, hf⟩
    exact ⟨f, Lp.ext ((liftMap_ae μ ν f).trans hf.symm)⟩

end HotSpots.ProductAverage
