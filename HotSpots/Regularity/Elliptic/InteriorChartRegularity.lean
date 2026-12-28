import HotSpots.Regularity.Elliptic.InteriorFiniteRegularity
import HotSpots.Regularity.Elliptic.ChartEllipticBounds
import HotSpots.Regularity.Elliptic.ChartNeumannTransport
import HotSpots.Regularity.Elliptic.RawWeakOrderPullback

/-! Apply the constructed interior estimate to the actual chart pullback
of the original full weighted Neumann equation. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ContDiff

namespace HotSpots
open Rectangles WeakArray
variable {n m : ℕ} {r R : ℝ} {D : Set (Space (n + 1))}
  {w u F : Space (n + 1) → ℝ} {Du : Space (n + 1) → Space (n + 1)}

theorem neumann_interior_chart_finite_order (T : SmoothVolumeChart (n + 1))
    (hD : IsOpen D) (hbD : Bornology.IsBounded D)
    (hw : ContDiff ℝ ∞ w) (hp : ∀ x, 0 < w x)
    (hu : HasH1Gradient D u Du) (hF : RawOrder D m F) (heq : NeumannEquation D w Du F)
    (hr : 0 < r) (hrR : r < R)
    (hUD : T.homeomorph.symm ⁻¹' interiorBox n R ⊆ D)
    (hcover : D ∩ (T.homeomorph.symm ⁻¹' fullBox (n + 1) R) ⊆ T.homeomorph.symm ⁻¹' interiorBox n R) :
    RawOrder (interiorBox n r) (m + 2) (u ∘ T.homeomorph) := by
  have hinside : interiorBox n R ⊆ T.homeomorph ⁻¹' D := by
    intro x hx
    exact hUD (by simpa only [mem_preimage, Homeomorph.symm_apply_apply] using hx)
  have huv := (VolumePullback.weak_bounded T.homeomorph T.smooth T.preserving hD hbD hu).restrict hinside
  have hf : RawOrder (interiorBox n R) m (fun x => w (T.homeomorph x) * F (T.homeomorph x)) :=
    ((hF.pullback T hD hbD).restrict hinside).smooth_mul (interiorBox_open n R) (interiorBox_bounded n R)
      (hw.comp T.smooth)
  obtain ⟨A, hA⟩ := T.exists_interior_coefficients hw hp (hr.trans hrR)
  let z : InteriorPDE.Solution A := {
    u := u ∘ T.homeomorph
    Du := fun x => (T.jacobian x).adjoint (Du (T.homeomorph x))
    f := fun x => w (T.homeomorph x) * F (T.homeomorph x)
    G := fun _ => 0
    DG := fun _ _ => 0
    weak := huv
    source := hf.memLp
    vector := MemLp.zero
    vector_weak := fun i => by simpa only [inner_zero_right] using HasH1Gradient.zero (interiorBox n R)
    equation := by
      intro φ Dφ hφ ha
      obtain ⟨K, hK, hKΩ, hz⟩ := ha
      rw [hA]
      have he := heq.chart_test T (interiorBox_open n R) (interiorBox_bounded n R) hφ
        (box_open _ _) (box_bounded _ _) hUD hcover hK hKΩ hz
      simpa only [inner_zero_right, inner_zero_left, integral_zero, add_zero] using he }
  have hAsm : ContDiff ℝ ∞ A.matrix := by rw [hA]; exact T.ellipticMatrix_smooth hw
  have hG (i : Fin (n + 1)) : RawOrder (interiorBox n R) (m + 1) (z.sourceComponent i) := by
    change RawOrder (interiorBox n R) (m + 1) (fun _ => inner ℝ (EuclideanSpace.single i 1) (0 : Space (n + 1)))
    simpa only [inner_zero_right] using! RawOrder.zero (interiorBox n R) (m + 1)
  exact A.finite_order m hAsm hr hrR z hf hG

end HotSpots
