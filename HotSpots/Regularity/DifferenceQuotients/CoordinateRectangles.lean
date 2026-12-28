import HotSpots.Sobolev.Cylinder.CylinderCoordinates

/-! Rectangles in the original Euclidean coordinates, with their elementary
open, convex, bounded geometry and coordinate permutations. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.Rectangles
variable {d : ℕ}

def box (lo hi : Fin d → ℝ) : Set (Space d) := {x | ∀ i, x i ∈ Ioo (lo i) (hi i)}

theorem box_eq_iInter (lo hi : Fin d → ℝ) : box lo hi =
    ⋂ i, (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d => ℝ) i) ⁻¹' Ioo (lo i) (hi i) := by
  ext x
  simp [box]

theorem box_open (lo hi : Fin d → ℝ) : IsOpen (box lo hi) := by
  rw [box_eq_iInter]
  exact isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d => ℝ) i).continuous

theorem box_convex (lo hi : Fin d → ℝ) : Convex ℝ (box lo hi) := by
  rw [box_eq_iInter]
  exact convex_iInter fun i => (convex_Ioo _ _).linear_preimage
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d => ℝ) i).toLinearMap

theorem box_bounded (lo hi : Fin d → ℝ) : Bornology.IsBounded (box lo hi) := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).toHomeomorph
  have hk : IsCompact (e ⁻¹' Set.pi univ (fun i => Icc (lo i) (hi i))) :=
    e.isCompact_preimage.mpr (isCompact_univ_pi fun i => isCompact_Icc)
  apply hk.isBounded.subset
  intro x hx i _
  exact Ioo_subset_Icc_self (hx i)

theorem box_nonempty {lo hi : Fin d → ℝ} (h : ∀ i, lo i < hi i) : (box lo hi).Nonempty := by
  refine ⟨WithLp.toLp 2 (fun i => (lo i + hi i) / 2), fun i => ?_⟩
  change lo i < (lo i + hi i) / 2 ∧ (lo i + hi i) / 2 < hi i
  constructor <;> linarith [h i]

def permute (e : Fin d ≃ Fin d) : Space d ≃ₗᵢ[ℝ] Space d :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e

theorem permute_apply (e : Fin d ≃ Fin d) (x : Space d) (i : Fin d) :
    permute e x i = x (e.symm i) := rfl

theorem permute_single (e : Fin d ≃ Fin d) (a : Fin d) :
    permute e (EuclideanSpace.single a 1) = EuclideanSpace.single (e a) 1 :=
  EuclideanSpace.piLpCongrLeft_single e a 1

theorem permute_box (e : Fin d ≃ Fin d) (lo hi : Fin d → ℝ) :
    permute e ⁻¹' box lo hi = box (lo ∘ e) (hi ∘ e) := by
  ext x
  change (∀ i, x (e.symm i) ∈ Ioo (lo i) (hi i)) ↔
    ∀ i, x i ∈ Ioo (lo (e i)) (hi (e i))
  constructor
  · intro hx i
    simpa only [Equiv.symm_apply_apply] using hx (e i)
  · intro hx i
    simpa only [Equiv.apply_symm_apply] using hx (e.symm i)

end HotSpots.Rectangles
