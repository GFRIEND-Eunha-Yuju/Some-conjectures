import Q473.DepthBridge.GroundMap
import Q473.DepthBridge.ProductEntry
import Q473.Variety.NaturalEnd

/-! The Coleman catalogue for endomorphisms over the ground field. -/

noncomputable section
namespace Q473.DepthBridge

open Q473.ModelBridge Q473.Variety

section Evaluation

variable {K : Type} [Field K] (A : AbelianVariety K)

/-- Both descriptions give the same additive operation on every test scheme. -/
def groundMapEquivNatural : GroundMap A A ≃ A.NaturalEnd where
  toFun f := ⟨f.app, fun _ _ u x => (f.natural u x).symm⟩
  invFun e := ⟨e.val, fun {S T} u x => (e.property S T u x).symm⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Evaluation on geometric points, with codomain restricted to the
geometric endomorphisms commuting with the full Galois action. -/
def naturalToFixed : A.NaturalEnd →+* ↥(fixedEndRing A ⊥) where
  toFun e := ((groundMapEquivNatural A).symm e).asEnd
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

@[simp] theorem naturalToFixed_val (e : A.NaturalEnd) :
    (naturalToFixed A e).val = A.endPoints e := rfl

@[simp] theorem naturalToFixed_groundMap (f : GroundMap A A) :
    naturalToFixed A (groundMapEquivNatural A f) = f.asEnd := rfl

theorem naturalToFixed_bijective_iff :
    Function.Bijective (naturalToFixed A) ↔
      Function.Bijective (fun f : GroundMap A A => f.asEnd) :=
  ⟨fun h => h.comp (groundMapEquivNatural A).bijective,
    fun h => h.comp (groundMapEquivNatural A).symm.bijective⟩

def naturalFixedEquiv (h : Function.Bijective (naturalToFixed A)) :
    A.NaturalEnd ≃+* ↥(fixedEndRing A ⊥) :=
  RingEquiv.ofBijective (naturalToFixed A) h

@[simp] theorem naturalFixedEquiv_val (h : Function.Bijective (naturalToFixed A))
    (e : A.NaturalEnd) : (naturalFixedEquiv A h e).val = A.endPoints e := rfl

end Evaluation

/-- The catalogue consists of rings of natural group endomorphisms on all
test schemes over the number field of each entry. -/
def NaturalColeman : Prop :=
  ∀ a D : ℕ, ∃ s : Set (ProductEntry a D), s.Finite ∧
    ∀ i : ProductEntry a D, ∃ j ∈ s,
      Nonempty (i.variety.NaturalEnd ≃+* j.variety.NaturalEnd)

theorem naturalColeman_of_equiv
    (equiv : ∀ {K : Type} [Field K] [NumberField K] (A : AbelianVariety K),
      Nonempty (A.NaturalEnd ≃+* ↥(fixedEndRing A ⊥)))
    (coleman : ProductColeman) : NaturalColeman := by
  intro a D
  obtain ⟨s, hs, cover⟩ := coleman a D
  refine ⟨s, hs, fun i => ?_⟩
  obtain ⟨j, hj, ⟨e⟩⟩ := cover i
  obtain ⟨ei⟩ := equiv i.variety
  obtain ⟨ej⟩ := equiv j.variety
  exact ⟨j, hj, ⟨(ei.trans e).trans ej.symm⟩⟩

theorem productColeman_of_natural
    (equiv : ∀ {K : Type} [Field K] [NumberField K] (A : AbelianVariety K),
      Nonempty (A.NaturalEnd ≃+* ↥(fixedEndRing A ⊥)))
    (coleman : NaturalColeman) : ProductColeman := by
  intro a D
  obtain ⟨s, hs, cover⟩ := coleman a D
  refine ⟨s, hs, fun i => ?_⟩
  obtain ⟨j, hj, ⟨e⟩⟩ := cover i
  obtain ⟨ei⟩ := equiv i.variety
  obtain ⟨ej⟩ := equiv j.variety
  exact ⟨j, hj, ⟨(ei.symm.trans e).trans ej⟩⟩

end Q473.DepthBridge
