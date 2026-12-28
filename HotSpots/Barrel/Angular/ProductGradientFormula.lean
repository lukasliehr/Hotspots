import HotSpots.Barrel.Angular.ProductGradientProjection

/-! Representative formulas for the vector-field projection use only
Fubini averages of actual L2 classes. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.ProductGradient

open Barrel

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
  (μ : Measure α) (ν : Measure β) [SFinite μ] [IsProbabilityMeasure ν]

theorem baseAverage_ae {k p : ℕ} (G : Lp (Space (k + p)) 2 (μ.prod ν)) :
    baseAverage μ ν k p G =ᵐ[μ]
      ProductAverage.average ν (fun z => baseMap k p (G z)) := by
  exact (ProductAverage.averageMap_ae μ ν (baseL2 (μ.prod ν) k p G)).trans
    (ProductAverage.average_congr μ ν (baseL2_ae (μ.prod ν) k p G))

variable {p : ℕ} (D : α × β → Space p) (hD : AEStronglyMeasurable D (μ.prod ν))
  (hunit : ∀ᵐ z ∂μ.prod ν, ‖D z‖ = 1)

omit [SFinite μ] [IsProbabilityMeasure ν] in
theorem radialRead_ae (G : Lp (Space p) 2 (μ.prod ν)) :
    radialRead μ ν D hD hunit G =ᵐ[μ.prod ν] (fun z => inner ℝ (D z) (G z)) :=
  L2InnerMultiplier.map_ae D hD zero_le_one (hunit.mono fun _ h => h.le) G

omit [SFinite μ] [IsProbabilityMeasure ν] in
theorem radialWrite_ae (f : Lp ℝ 2 (μ.prod ν)) :
    radialWrite μ ν D hD hunit f =ᵐ[μ.prod ν] (fun z => f z • D z) :=
  L2VectorMultiplier.map_ae D hD zero_le_one (hunit.mono fun _ h => h.le) f

theorem radialAverage_ae {k : ℕ} (G : Lp (Space (k + p)) 2 (μ.prod ν)) :
    radialAverage μ ν D hD hunit k G =ᵐ[μ]
      ProductAverage.average ν (fun z => inner ℝ (D z) (fiberMap k p (G z))) := by
  have hr := (radialRead_ae μ ν D hD hunit (fiberL2 (μ.prod ν) k p G)).trans
    ((fiberL2_ae (μ.prod ν) k p G).mono fun z hz => congrArg (inner ℝ (D z)) hz)
  exact (ProductAverage.averageMap_ae μ ν _).trans (ProductAverage.average_congr μ ν hr)

theorem projection_ae {k : ℕ} (G : Lp (Space (k + p)) 2 (μ.prod ν)) :
    projection μ ν D hD hunit k G =ᵐ[μ.prod ν] (fun z => (coordinates k p).symm
      (ProductAverage.average ν (fun q => baseMap k p (G q)) z.1,
        ProductAverage.average ν (fun q => inner ℝ (D q) (fiberMap k p (G q))) z.1 • D z)) := by
  let b := ProductAverage.liftMap μ ν (baseAverage μ ν k p G)
  let r := ProductAverage.liftMap μ ν (radialAverage μ ν D hD hunit k G)
  have hb := (ProductAverage.liftMap_ae μ ν (baseAverage μ ν k p G)).trans
    ((measurePreserving_fst (μ := μ) (ν := ν)).quasiMeasurePreserving.ae_eq (baseAverage_ae μ ν G))
  have hr := (ProductAverage.liftMap_ae μ ν (radialAverage μ ν D hD hunit k G)).trans
    ((measurePreserving_fst (μ := μ) (ν := ν)).quasiMeasurePreserving.ae_eq
      (radialAverage_ae μ ν D hD hunit G))
  rw [projection_apply]
  filter_upwards [Lp.coeFn_add (includeBaseL2 (μ.prod ν) k p b)
      (includeFiberL2 (μ.prod ν) k p (radialWrite μ ν D hD hunit r)),
    includeBaseL2_ae (μ.prod ν) k p b,
    includeFiberL2_ae (μ.prod ν) k p (radialWrite μ ν D hD hunit r),
    radialWrite_ae μ ν D hD hunit r, hb, hr] with z hs hbi hri hwr hba hra
  rw [hs, Pi.add_apply, hbi, hri, hwr]
  change baseInclusion k p (b z) + fiberInclusion k p (r z • D z) = _
  rw [show b z = _ from hba, show r z = _ from hra]
  apply (coordinates k p).injective
  rw [map_add, baseInclusion_coordinates, fiberInclusion_coordinates,
    (coordinates k p).apply_symm_apply]
  simp

end HotSpots.ProductGradient
