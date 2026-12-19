import Q478.DescOpen
import Q478.DescGalois
import Mathlib.Topology.Sets.Closeds

namespace Q478
open TopologicalSpace

/-- A geometric interpretation of a successfully decoded positive-dimensional
certificate. All maps into the old node use its relative topology. -/
structure CutData {X : Type} [TopologicalSpace X] (D : Closeds X) (target : Set X) where
  W : Type
  V : Type
  I : Type
  topW : TopologicalSpace W
  topV : TopologicalSpace V
  irr : @IrreducibleSpace W topW
  fin : Finite I
  cut : I → Set W
  rational : I → Set W
  closed : ∀ i, @IsClosed W topW (cut i)
  proper : ∀ i, cut i ≠ Set.univ
  bound : ∀ i, rational i ⊆ cut i
  g : V → W
  f : V → D
  cont : @Continuous V W topV topW g
  dense : letI := topW; DenseRange g
  op : @IsOpenMap V D topV _ f
  lift : ∀ v, (f v).val ∈ target → ∃ i, g v ∈ rational i

variable {X : Type} [TopologicalSpace X] {D : Closeds X} {target : Set X}

def CutData.removed (c : CutData D target) : Set D :=
  c.f '' (c.g ⁻¹' (⋃ i, c.cut i)ᶜ)

theorem CutData.sound (c : CutData D target) (ht : target ⊆ D) :
    ∃ U : Set X, IsOpen U ∧ ((D : Set X) ∩ U).Nonempty ∧ Disjoint U target ∧
      (Subtype.val : D → X) ⁻¹' U = c.removed := by
  letI := c.topW
  letI := c.topV
  letI := c.irr
  letI := c.fin
  obtain ⟨ho, y, hy⟩ := Desc.removal_open_nonempty c.cut c.closed c.proper
    c.g c.cont c.dense c.f c.op
  obtain ⟨U, hu, he⟩ := isOpen_induced_iff.mp ho
  refine ⟨U, hu, ⟨y.val, y.property, ?_⟩, Set.disjoint_left.mpr ?_, he⟩
  · rw [← he] at hy
    exact hy
  · intro x hx htarget
    have h : (⟨x, ht htarget⟩ : D) ∈ (Subtype.val : D → X) ⁻¹' U := hx
    rw [he] at h
    obtain ⟨v, hv, heq⟩ := h
    obtain ⟨i, hi⟩ := c.lift v (by rw [heq]; exact htarget)
    exact hv (Set.mem_iUnion.mpr ⟨i, c.bound i hi⟩)

end Q478

