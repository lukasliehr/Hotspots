import HotSpots.Sobolev.Cylinder.SobolevTranslation
import HotSpots.Sobolev.Cylinder.CylinderGeometry

/-! Cylinders on arbitrary axial intervals and their isometric translation
to the previously constructed cylinder on (0,A). -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Metric

namespace HotSpots.Cylinder

def slab {n : ℕ} (a b : ℝ) (B : Set (Space n)) : Set (Space (n + 1)) :=
  coordinate n ⁻¹' (Ioo a b ×ˢ B)

def shiftVector (n : ℕ) (a : ℝ) : Space (n + 1) := point n (a, 0)

theorem point_add_shift (n : ℕ) (s a : ℝ) (y : Space n) :
    point n (s, y) + shiftVector n a = point n (s + a, y) := by
  rw [shiftVector, ← map_add]
  congr 1
  exact Prod.ext rfl (add_zero y)

theorem translation_slab {n : ℕ} (a b : ℝ) (B : Set (Space n)) :
    Translation.domain (shiftVector n a) (slab a b B) = domain (b - a) B := by
  ext z
  change ((coordinate n (z + shiftVector n a)).1 ∈ Ioo a b ∧
    (coordinate n (z + shiftVector n a)).2 ∈ B) ↔
    ((coordinate n z).1 ∈ Ioo 0 (b - a) ∧ (coordinate n z).2 ∈ B)
  rw [map_add]
  simp only [shiftVector, coordinate_point, Prod.fst_add, Prod.snd_add, add_zero, mem_Ioo]
  constructor
  · rintro ⟨⟨h1, h2⟩, hy⟩
    exact ⟨⟨by linarith, by linarith⟩, hy⟩
  · rintro ⟨⟨h1, h2⟩, hy⟩
    exact ⟨⟨by linarith, by linarith⟩, hy⟩

theorem slab_open {n : ℕ} {a b : ℝ} {B : Set (Space n)} (ho : IsOpen B) :
    IsOpen (slab a b B) := (isOpen_Ioo.prod ho).preimage (coordinate n).continuous

theorem slab_convex {n : ℕ} {a b : ℝ} {B : Set (Space n)} (hc : Convex ℝ B) :
    Convex ℝ (slab a b B) :=
  ((convex_Ioo a b).prod hc).linear_preimage (coordinate n).toLinearMap

theorem slab_nonempty {n : ℕ} {a b : ℝ} {B : Set (Space n)} (hab : a < b) (hn : B.Nonempty) :
    (slab a b B).Nonempty := by
  obtain ⟨y, hy⟩ := hn
  refine ⟨point n ((a + b) / 2, y), ?_⟩
  change coordinate n (point n ((a + b) / 2, y)) ∈ Ioo a b ×ˢ B
  rw [coordinate_point]
  exact ⟨⟨by linarith, by linarith⟩, hy⟩

theorem slab_bounded {n : ℕ} {a b : ℝ} {B : Set (Space n)} (hb : Bornology.IsBounded B) :
    Bornology.IsBounded (slab a b B) := by
  have he : slab a b B = point n '' (Ioo a b ×ˢ B) := by
    ext z
    constructor
    · intro hz
      exact ⟨coordinate n z, hz, point_coordinate n z⟩
    · rintro ⟨p, hp, rfl⟩
      simpa only [slab, mem_preimage, coordinate_point] using hp
  rw [he]
  exact (point n).lipschitz.isBounded_image ((isBounded_Ioo a b).prod hb)

theorem slab_mono {n : ℕ} {a b c e : ℝ} {B : Set (Space n)} (hca : c ≤ a) (hbe : b ≤ e) :
    slab a b B ⊆ slab c e B := by
  intro z hz
  exact ⟨⟨hca.trans_lt hz.1.1, hz.1.2.trans_le hbe⟩, hz.2⟩

theorem shift_mem_slab_closure {n : ℕ} (a b : ℝ) (B : Set (Space n))
    {z : Space (n + 1)} (hz : z ∈ closure (domain (b - a) B)) :
    z + shiftVector n a ∈ closure (slab a b B) := by
  have he : (fun x => x + shiftVector n a) ⁻¹' closure (slab a b B) =
      closure (domain (b - a) B) := by
    change (Homeomorph.addRight (shiftVector n a)) ⁻¹' closure (slab a b B) = _
    rw [(Homeomorph.addRight (shiftVector n a)).preimage_closure]
    change closure (Translation.domain (shiftVector n a) (slab a b B)) = _
    rw [translation_slab]
  change z ∈ (fun x => x + shiftVector n a) ⁻¹' closure (slab a b B)
  rw [he]
  exact hz

def toCanonical {n : ℕ} (a b : ℝ) (B : Set (Space n)) :
    Sobolev.graph (slab a b B) →ₗᵢ[ℝ] Sobolev.graph (domain (b - a) B) :=
  Sobolev.translateTo (shiftVector n a) (slab a b B) (domain (b - a) B) (translation_slab a b B)

theorem toCanonical_scalar {n : ℕ} (a b : ℝ) (B : Set (Space n)) (u : Sobolev.graph (slab a b B)) :
    Sobolev.scalarMap (domain (b - a) B) (toCanonical a b B u) =ᵐ[volume.restrict (domain (b - a) B)]
      (fun z => Sobolev.scalarMap (slab a b B) u (z + shiftVector n a)) :=
  Sobolev.translateTo_scalar _ _ _ _ u

theorem toCanonical_gradient {n : ℕ} (a b : ℝ) (B : Set (Space n)) (u : Sobolev.graph (slab a b B)) :
    Sobolev.gradientMap (domain (b - a) B) (toCanonical a b B u) =ᵐ[volume.restrict (domain (b - a) B)]
      (fun z => Sobolev.gradientMap (slab a b B) u (z + shiftVector n a)) :=
  Sobolev.translateTo_gradient _ _ _ _ u

theorem shift_congr_ae {n : ℕ} {E : Type*} (a b : ℝ) (B : Set (Space n))
    {f g : Space (n + 1) → E} (he : f =ᵐ[volume.restrict (slab a b B)] g) :
    (fun z => f (z + shiftVector n a)) =ᵐ[volume.restrict (domain (b - a) B)]
      (fun z => g (z + shiftVector n a)) := by
  rw [← translation_slab a b B]
  exact Translation.congr_ae _ he

end HotSpots.Cylinder
