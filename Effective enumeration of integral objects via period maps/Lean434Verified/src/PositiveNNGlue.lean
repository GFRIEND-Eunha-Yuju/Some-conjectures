import OAI.NumberTheory.Transcendence.Geo.Scheme.Normalize

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace Positive
set_option maxHeartbeats 4500000
set_option synthInstance.maxSize 4000
set_option backward.isDefEq.respectTransparency false

def nnNormal (X : Scheme.{0}) : Prop :=
  ∀ x : X, IsDomain (X.Os x) ∧ IsIntegrallyClosed (X.Os x)

theorem nn_open {X Y : Scheme.{0}} (f : X ⟶ Y) [IsOpenImmersion f]
    (h : nnNormal X) (x : X) :
    IsDomain (Y.Os (f x)) ∧ IsIntegrallyClosed (Y.Os (f x)) := by
  have hb : Function.Bijective (f.mapOs x) := ConcreteCategory.bijective_of_isIso (f.stalkMap x)
  let e := RingEquiv.ofBijective (f.mapOs x) hb
  haveI : IsDomain (X.Os x) := (h x).1
  haveI : IsIntegrallyClosed (X.Os x) := (h x).2
  haveI : IsDomain (Y.Os (f x)) := hb.injective.isDomain (f.mapOs x)
  exact ⟨inferInstance, IsIntegrallyClosed.of_equiv e.symm⟩

theorem nn_iso {X Y : Scheme.{0}} (f : X ⟶ Y) [IsIso f] (h : nnNormal X) : nnNormal Y := by
  intro y
  obtain ⟨x,rfl⟩ := f.surjective y
  exact nn_open f h x

theorem nn_coprod {X Y : Scheme.{0}} (hx : nnNormal X) (hy : nnNormal Y) :
    nnNormal (X ⨿ Y) := by
  intro z
  obtain ⟨x | y, rfl⟩ := (coprodMk X Y).surjective z
  · rw [coprodMk_inl]
    exact nn_open coprod.inl hx x
  · rw [coprodMk_inr]
    exact nn_open coprod.inr hy y

theorem nn_empty {U W : Scheme.{0}} [IsEmpty U] (j : U ⟶ W) [QuasiCompact j]
    [QuasiSeparated j] : nnNormal j.normalization := by
  intro x
  have hx : x ∈ closure (Set.range j.toNormalization) := j.toNormalization.denseRange x
  rw [Set.range_eq_empty, closure_empty] at hx
  exact hx.elim

theorem nn_split {U V D W : Scheme.{0}} (j : U ⟶ W) [QuasiCompact j] [QuasiSeparated j]
    (i : V ⟶ U) (k : D ⟶ U) [IsOpenImmersion i] [IsOpenImmersion k]
    [QuasiCompact i] [QuasiCompact k] (e : IsColimit (BinaryCofan.mk i k))
    (hi : nnNormal (i ≫ j).normalization) (hk : nnNormal (k ≫ j).normalization) :
    nnNormal j.normalization :=
  nn_iso (j.normalizationCoprodIso e).hom (nn_coprod hi hk)

theorem nn_local {U W : Scheme.{0}} (j : U ⟶ W) [QuasiCompact j] [QuasiSeparated j]
    (h : ∀ V : W.Opens, IsAffineOpen V → nnNormal (pullback.snd j V.ι).normalization) :
    nnNormal j.normalization := by
  intro x
  obtain ⟨V,hV,hx,-⟩ := exists_isAffineOpen_mem_and_subset
    (show j.fromNormalization x ∈ (⊤ : W.Opens) from trivial)
  have hr : x ∈ Set.range (pullback.fst j.fromNormalization V.ι) := by
    rw [IsOpenImmersion.range_pullbackFst]
    exact ⟨⟨_,hx⟩,rfl⟩
  obtain ⟨y,rfl⟩ := hr
  exact nn_open (pullback.fst j.fromNormalization V.ι)
    (nn_iso (j.normalizationPullback V.ι) (h V hV)) y

#print axioms nn_empty
#print axioms nn_split
#print axioms nn_local
end Positive
