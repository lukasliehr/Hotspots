import HotSpots.Barrel.RadialSpectrum.FiberwiseScaling

/-! The exact power Jacobian for a variable positive radius. The base
measure may already be restricted to the actual open base. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Classical

namespace HotSpots.MeasureTransport

def unitRadial (p : ℕ) : Measure ℝ :=
  (volume.restrict (Ioo (0 : ℝ) 1)).withDensity (fun s => ENNReal.ofReal (s ^ (p - 1)))

def radialWindow {α : Type*} (R : α → ℝ) : Set (α × ℝ) :=
  {q | 0 < q.2 ∧ q.2 < R q.1}

def radialDensity {α : Type*} (p : ℕ) (R : α → ℝ) (w : α → ℝ≥0∞) : α × ℝ → ℝ≥0∞ :=
  (radialWindow R).indicator (fun q => w q.1 * ENNReal.ofReal (q.2 ^ (p - 1)))

theorem radialWindow_measurable {α : Type*} [MeasurableSpace α] {R : α → ℝ}
    (hR : Measurable R) : MeasurableSet (radialWindow R) :=
  (measurableSet_lt measurable_const measurable_snd).inter
    (measurableSet_lt measurable_snd (hR.comp measurable_fst))

theorem radialDensity_measurable {α : Type*} [MeasurableSpace α] (p : ℕ)
    {R : α → ℝ} (hR : Measurable R) {w : α → ℝ≥0∞} (hw : Measurable w) :
    Measurable (radialDensity p R w) :=
  ((hw.comp measurable_fst).mul (measurable_snd.pow_const _).ennreal_ofReal).indicator
    (radialWindow_measurable hR)

theorem radialWindow_scale {α : Type*} {R : α → ℝ} (hpos : ∀ x, 0 < R x) (q : α × ℝ) :
    fiberScale R q ∈ radialWindow R ↔ q.2 ∈ Ioo (0 : ℝ) 1 := by
  change 0 < R q.1 * q.2 ∧ R q.1 * q.2 < R q.1 ↔ 0 < q.2 ∧ q.2 < 1
  have hlt : R q.1 * q.2 < R q.1 ↔ q.2 < 1 := by
    simpa only [mul_one] using
      (mul_lt_mul_iff_right₀ (hpos q.1) : R q.1 * q.2 < R q.1 * 1 ↔ q.2 < 1)
  rw [mul_pos_iff_of_pos_left (hpos q.1), hlt]

theorem radialDensity_scale {α : Type*} {p : ℕ} (hp : 0 < p) {R : α → ℝ}
    (hpos : ∀ x, 0 < R x) (w : α → ℝ≥0∞) (q : α × ℝ) :
    ENNReal.ofReal (R q.1) * radialDensity p R w (fiberScale R q) =
      (w q.1 * ENNReal.ofReal (R q.1 ^ p)) *
        (Ioo (0 : ℝ) 1).indicator (fun s => ENNReal.ofReal (s ^ (p - 1))) q.2 := by
  by_cases hs : q.2 ∈ Ioo (0 : ℝ) 1
  · rw [radialDensity, indicator_of_mem ((radialWindow_scale hpos q).mpr hs), indicator_of_mem hs]
    change ENNReal.ofReal (R q.1) * (w q.1 * ENNReal.ofReal ((R q.1 * q.2) ^ (p - 1))) = _
    rw [mul_pow, ENNReal.ofReal_mul (pow_nonneg (hpos q.1).le _)]
    have he : ENNReal.ofReal (R q.1) * ENNReal.ofReal (R q.1 ^ (p - 1)) =
        ENNReal.ofReal (R q.1 ^ p) := by
      rw [← ENNReal.ofReal_mul (hpos q.1).le, ← pow_succ', Nat.sub_add_cancel hp]
    calc
      _ = (w q.1 * (ENNReal.ofReal (R q.1) * ENNReal.ofReal (R q.1 ^ (p - 1)))) *
          ENNReal.ofReal (q.2 ^ (p - 1)) := by ring
      _ = _ := by rw [he]
  · rw [radialDensity, indicator_of_notMem (mt (radialWindow_scale hpos q).mp hs),
      indicator_of_notMem hs, mul_zero, mul_zero]

theorem fiberScale_radial_preserving {α : Type*} [MeasurableSpace α] (μ : Measure α) [SFinite μ]
    {p : ℕ} (hp : 0 < p) {R : α → ℝ} (hR : Measurable R) (hpos : ∀ x, 0 < R x)
    {w : α → ℝ≥0∞} (hw : Measurable w) :
    MeasurePreserving (fiberScale R)
      ((μ.withDensity (fun x => w x * ENNReal.ofReal (R x ^ p))).prod (unitRadial p))
      ((μ.prod volume).withDensity (radialDensity p R w)) := by
  have h := withDensity_map (fiberScale_preserving μ hR (Eventually.of_forall hpos))
    (radialDensity_measurable p hR hw)
  rw [prod_withDensity_left hR.ennreal_ofReal] at h
  have hm₁ : Measurable (fun q : α × ℝ => ENNReal.ofReal (R q.1)) :=
    (hR.comp measurable_fst).ennreal_ofReal
  have hm₂ : Measurable (fun q => radialDensity p R w (fiberScale R q)) :=
    (radialDensity_measurable p hR hw).comp (fiberScale_measurable hR)
  rw [← withDensity_mul _ hm₁ hm₂] at h
  change MeasurePreserving (fiberScale R)
    ((μ.prod volume).withDensity (fun q => ENNReal.ofReal (R q.1) *
      radialDensity p R w (fiberScale R q))) _ at h
  have he := funext (radialDensity_scale hp hpos w)
  rw [he] at h
  have hm₃ : Measurable (fun x => w x * ENNReal.ofReal (R x ^ p)) :=
    hw.mul (hR.pow_const p).ennreal_ofReal
  have hm₄ : Measurable ((Ioo (0 : ℝ) 1).indicator (fun s => ENNReal.ofReal (s ^ (p - 1)))) :=
    (measurable_id.pow_const _).ennreal_ofReal.indicator measurableSet_Ioo
  rw [unitRadial, ← withDensity_indicator measurableSet_Ioo, prod_withDensity hm₃ hm₄]
  exact h

end HotSpots.MeasureTransport
