import OAI.NumberTheory.Transcendence.Geo.Point.Sub
import OAI.NumberTheory.Transcendence.Geo.Proj.Projective
import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth
import Mathlib

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
namespace Positive
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 6000
set_option backward.isDefEq.respectTransparency false

theorem ret_clopen_family (X : SchFT ℂ) [IsAffine X.X] [IsQuasiProjective X.π]
    (hn : ∀ x : X.X, IsDomain (X.X.Os x) ∧ IsIntegrallyClosed (X.X.Os x)) :
    ∃ (ι : Type) (_ : Finite ι) (A : ι → SchFT ℂ) (j : ∀ i, A i ⟶ X),
      (∀ i, IsQuasiProjective (A i).π) ∧ (∀ i, IsAffine (A i).X) ∧
      (∀ i, IrreducibleSpace (A i).X) ∧
      (∀ i, ∀ x : (A i).X, IsDomain ((A i).X.Os x) ∧ IsIntegrallyClosed ((A i).X.Os x)) ∧
      (∀ i, IsOpenImmersion (j i).hom) ∧ (∀ i, IsClosedImmersion (j i).hom) ∧
      (∀ x : X.X, ∃ i, x ∈ Set.range (j i).hom) ∧
      (∀ i k : ι, ∀ x : X.X, x ∈ Set.range (j i).hom → x ∈ Set.range (j k).hom → i = k) := by
  have : AlgebraicGeometry.IsNoetherian X.X := {}
  have := AlgebraicGeometry.IsNoetherian.noetherianSpace (X := X.X)
  let I := irreducibleComponents X.X
  have hfin : Finite I := TopologicalSpace.NoetherianSpace.finite_irreducibleComponents
  have hd (x : X.X) := (hn x).1
  have hc (i : I) := Scheme.isClopen_component hd i.property
  let U (i : I) : X.X.Opens := ⟨i.val, (hc i).isOpen⟩
  have hclosed (i : I) : IsClosedImmersion (U i).ι :=
    .of_isPreimmersion _ (by rw [(U i).range_ι]; exact (hc i).isClosed)
  refine ⟨I, hfin, fun i => X.openSub (U i), fun i => X.openImm (U i),
    ?_, ?_, ?_, ?_, fun i => inferInstanceAs (IsOpenImmersion (U i).ι), hclosed, ?_, ?_⟩
  · intro i
    have : IsQuasiProjective (U i).ι := .of_isImmersion _
    exact inferInstanceAs (IsQuasiProjective ((U i).ι ≫ X.π))
  · intro i
    exact isAffine_of_isAffineHom (U i).ι
  · intro i
    exact isIrreducible_iff_irreducibleSpace.mp i.property.1
  · intro i x
    obtain ⟨hdom, hic⟩ := hn ((U i).ι x)
    let e : X.X.Os ((U i).ι x) ≃+* (X.openSub (U i)).X.Os x :=
      RingEquiv.ofBijective ((U i).ι.mapOs x)
        (ConcreteCategory.bijective_of_isIso ((U i).ι.stalkMap x))
    have h : IsDomain ((X.openSub (U i)).X.Os x) := e.symm.injective.isDomain _
    exact ⟨h, IsIntegrallyClosed.of_equiv e⟩
  · intro x
    let i : I := ⟨_, irreducibleComponent_mem_irreducibleComponents x⟩
    exact ⟨i, (⟨x, mem_irreducibleComponent⟩ : U i), rfl⟩
  · intro i k x hi hk
    change x ∈ Set.range (U i).ι at hi
    change x ∈ Set.range (U k).ι at hk
    rw [Scheme.Opens.range_ι] at hi hk
    exact Subtype.ext ((Scheme.connectedComponent_eq hd i.property hi).symm.trans
      (Scheme.connectedComponent_eq hd k.property hk))

end Positive

