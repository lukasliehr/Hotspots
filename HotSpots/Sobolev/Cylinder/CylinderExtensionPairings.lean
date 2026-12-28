import HotSpots.Sobolev.Cylinder.CylinderHalfExtensions

/-! Exact factor-two scalar and energy pairings for the unnormalized
half extensions. These identities retain arbitrary admissible tests. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.Sobolev

theorem energy_neg_neg {d : ℕ} {K : Set (Space d)} (u v : graph K) : energy (-u) (-v) = energy u v := by
  unfold energy
  rw [map_neg, map_neg, inner_neg_neg]

theorem scalar_inner_neg_neg {d : ℕ} {K : Set (Space d)} (u v : graph K) :
    inner ℝ (scalarMap K (-u)) (scalarMap K (-v)) = inner ℝ (scalarMap K u) (scalarMap K v) := by
  rw [map_neg, map_neg, inner_neg_neg]

end HotSpots.Sobolev

namespace HotSpots.Cylinder

theorem reflected_negative_scalar_pairing {n : ℕ} (A : ℝ) (B : Set (Space n))
    (u v : Sobolev.graph (domain A B)) :
    inner ℝ (Sobolev.scalarMap _ (-reflectPositive A B u)) (Sobolev.scalarMap _ (-reflectPositive A B v)) +
      inner ℝ (Sobolev.scalarMap _ u) (Sobolev.scalarMap _ v) =
      2 * inner ℝ (Sobolev.scalarMap _ u) (Sobolev.scalarMap _ v) := by
  have h₁ := Sobolev.scalar_inner_neg_neg (reflectPositive A B u) (reflectPositive A B v)
  have h₂ := reflectPositive_scalar_inner A B u v
  linarith

variable {n : ℕ} {A : ℝ} {B : Set (Space n)} (hA : 0 < A) (ho : IsOpen B)
  (hb : Bornology.IsBounded B) (hc : Convex ℝ B) (hn : B.Nonempty)

theorem evenExtension_scalar_inner (u v : Sobolev.graph (domain A B)) :
    inner ℝ (Sobolev.scalarMap _ (evenExtension hA ho hb hc hn u))
      (Sobolev.scalarMap _ (evenExtension hA ho hb hc hn v)) =
      2 * inner ℝ (Sobolev.scalarMap _ u) (Sobolev.scalarMap _ v) := by
  calc
    _ = inner ℝ (Sobolev.scalarMap _ (reflectPositive A B u)) (Sobolev.scalarMap _ (reflectPositive A B v)) +
        inner ℝ (Sobolev.scalarMap _ u) (Sobolev.scalarMap _ v) :=
      glueSlabs_scalar_inner (neg_lt_zero.mpr hA) hA ho hb hc hn
        (evenCompatible hA ho hb hc hn u) (evenCompatible hA ho hb hc hn v)
    _ = _ := by rw [reflectPositive_scalar_inner]; ring

theorem evenExtension_energy (u v : Sobolev.graph (domain A B)) :
    Sobolev.energy (evenExtension hA ho hb hc hn u) (evenExtension hA ho hb hc hn v) =
      2 * Sobolev.energy u v := by
  calc
    _ = Sobolev.energy (reflectPositive A B u) (reflectPositive A B v) + Sobolev.energy u v :=
      glueSlabs_energy (neg_lt_zero.mpr hA) hA ho hb hc hn
        (evenCompatible hA ho hb hc hn u) (evenCompatible hA ho hb hc hn v)
    _ = _ := by rw [reflectPositive_energy]; ring

theorem oddExtension_scalar_inner (u v : halfZeroTrace hA ho hb hc hn) :
    inner ℝ (Sobolev.scalarMap _ (oddExtension hA ho hb hc hn u))
      (Sobolev.scalarMap _ (oddExtension hA ho hb hc hn v)) =
      2 * inner ℝ (Sobolev.scalarMap _ u.val) (Sobolev.scalarMap _ v.val) := by
  calc
    _ = inner ℝ (Sobolev.scalarMap _ (-reflectPositive A B u.val)) (Sobolev.scalarMap _ (-reflectPositive A B v.val)) +
        inner ℝ (Sobolev.scalarMap _ u.val) (Sobolev.scalarMap _ v.val) :=
      glueSlabs_scalar_inner (neg_lt_zero.mpr hA) hA ho hb hc hn
        (oddCompatible hA ho hb hc hn u) (oddCompatible hA ho hb hc hn v)
    _ = _ := reflected_negative_scalar_pairing A B u.val v.val

theorem oddExtension_energy (u v : halfZeroTrace hA ho hb hc hn) :
    Sobolev.energy (oddExtension hA ho hb hc hn u) (oddExtension hA ho hb hc hn v) =
      2 * Sobolev.energy u.val v.val := by
  calc
    _ = Sobolev.energy (-reflectPositive A B u.val) (-reflectPositive A B v.val) + Sobolev.energy u.val v.val :=
      glueSlabs_energy (neg_lt_zero.mpr hA) hA ho hb hc hn
        (oddCompatible hA ho hb hc hn u) (oddCompatible hA ho hb hc hn v)
    _ = _ := by rw [Sobolev.energy_neg_neg, reflectPositive_energy]; ring

theorem evenExtension_scalar_norm_sq (u : Sobolev.graph (domain A B)) :
    ‖Sobolev.scalarMap _ (evenExtension hA ho hb hc hn u)‖ ^ 2 = 2 * ‖Sobolev.scalarMap _ u‖ ^ 2 := by
  simpa only [real_inner_self_eq_norm_sq] using evenExtension_scalar_inner hA ho hb hc hn u u

theorem oddExtension_scalar_norm_sq (u : halfZeroTrace hA ho hb hc hn) :
    ‖Sobolev.scalarMap _ (oddExtension hA ho hb hc hn u)‖ ^ 2 = 2 * ‖Sobolev.scalarMap _ u.val‖ ^ 2 := by
  simpa only [real_inner_self_eq_norm_sq] using oddExtension_scalar_inner hA ho hb hc hn u u

end HotSpots.Cylinder
