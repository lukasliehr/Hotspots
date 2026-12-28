import HotSpots.Regularity.DifferenceQuotients.LastCoordinates

/-! The literal triangular graph map preserves volume by Fubini and translation
in the last coordinate. No Jacobian change-of-variables theorem is assumed. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ContDiff

namespace HotSpots.GraphShear
variable {n : ℕ}

def productMap (γ : Space n → ℝ) (z : ℝ × Space n) : ℝ × Space n := (z.1 + γ z.2, z.2)

def productHomeomorph {γ : Space n → ℝ} (hγ : Continuous γ) : (ℝ × Space n) ≃ₜ (ℝ × Space n) where
  toFun := productMap γ
  invFun z := (z.1 - γ z.2, z.2)
  left_inv z := by simp [productMap]
  right_inv z := by simp [productMap]
  continuous_toFun := (continuous_fst.add (hγ.comp continuous_snd)).prodMk continuous_snd
  continuous_invFun := (continuous_fst.sub (hγ.comp continuous_snd)).prodMk continuous_snd

def map (γ : Space n → ℝ) (x : Space (n + 1)) : Space (n + 1) :=
  LastCoordinates.point n (productMap γ (LastCoordinates.coordinate n x))

def homeomorph {γ : Space n → ℝ} (hγ : Continuous γ) : Space (n + 1) ≃ₜ Space (n + 1) :=
  (LastCoordinates.coordinate n).toHomeomorph.trans
    ((productHomeomorph hγ).trans (LastCoordinates.point n).toHomeomorph)

theorem homeomorph_apply {γ : Space n → ℝ} (hγ : Continuous γ) (x : Space (n + 1)) :
    homeomorph hγ x = map γ x := rfl

theorem map_last (γ : Space n → ℝ) (x : Space (n + 1)) :
    map γ x (Fin.last n) = x (Fin.last n) + γ (LastCoordinates.coordinate n x).2 := by
  simp only [map, LastCoordinates.point_last, productMap, LastCoordinates.coordinate_last]

theorem map_init (γ : Space n → ℝ) (x : Space (n + 1)) (i : Fin n) :
    map γ x i.castSucc = x i.castSucc := by
  simp only [map, LastCoordinates.point_init, productMap, LastCoordinates.coordinate_init]

theorem product_preserving {γ : Space n → ℝ} (hγ : Continuous γ) :
    MeasurePreserving (productMap γ) volume volume := by
  have hs : MeasurePreserving (fun z : Space n × ℝ => (z.1, z.2 + γ z.1))
      ((volume : Measure (Space n)).prod volume) ((volume : Measure (Space n)).prod volume) :=
    (MeasurePreserving.id (volume : Measure (Space n))).skew_product
      (by fun_prop) (Eventually.of_forall fun y => (measurePreserving_add_right volume (γ y)).map_eq)
  exact Measure.measurePreserving_swap.comp (hs.comp Measure.measurePreserving_swap)

theorem preserving {γ : Space n → ℝ} (hγ : Continuous γ) : MeasurePreserving (map γ) volume volume :=
  (LastCoordinates.point_preserving n).comp ((product_preserving hγ).comp (LastCoordinates.coordinate_preserving n))

theorem preserving_restrict {γ : Space n → ℝ} (hγ : Continuous γ) (O : Set (Space (n + 1))) :
    MeasurePreserving (map γ) (volume.restrict (map γ ⁻¹' O)) (volume.restrict O) := by
  refine ⟨(homeomorph hγ).continuous.measurable, ?_⟩
  have he := (homeomorph hγ).toMeasurableEquiv.restrict_map volume O
  change (Measure.map (map γ) volume).restrict O =
    Measure.map (map γ) (volume.restrict (map γ ⁻¹' O)) at he
  rw [← he, (preserving hγ).map_eq]

theorem integral {γ : Space n → ℝ} (hγ : Continuous γ) (O : Set (Space (n + 1)))
    (f : Space (n + 1) → ℝ) :
    (∫ x in map γ ⁻¹' O, f (map γ x)) = ∫ x in O, f x :=
  (preserving_restrict hγ O).integral_comp (homeomorph hγ).measurableEmbedding f

theorem contDiff {γ : Space n → ℝ} {m : ℕ∞ω} (hγ : ContDiff ℝ m γ) : ContDiff ℝ m (map γ) := by
  have hc := (LastCoordinates.coordinate n).contDiff (n := m)
  exact (LastCoordinates.point n).contDiff.comp ((hc.fst.add (hγ.comp hc.snd)).prodMk hc.snd)

end HotSpots.GraphShear
