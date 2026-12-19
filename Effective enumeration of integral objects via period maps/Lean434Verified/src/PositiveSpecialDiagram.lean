import PositiveCommonModel
import PositiveSpecialChain
import PositiveIsoRange

open AlgebraicGeometry CategoryTheory Limits Filter Bridge434.Cech
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
namespace Positive
noncomputable section
set_option maxHeartbeats 6500000
set_option synthInstance.maxSize 3500
set_option backward.isDefEq.respectTransparency false

variable {S : Scheme.{0}} {D : Atlas S}

def NodeCover (Z : SchFT qbar) (a : Z.X ⟶ D.U) : Prop :=
  ∃ (L : Scheme.{0}) (V N W : SchFT qbar)
    (j : L ⟶ V.X) (_ : IsOpenImmersion j)
    (q : V ⟶ N) (_ : IsFinite q.hom) (_ : Etale q.hom)
    (p : N ⟶ Z) (_ : IsFinite p.hom) (O : Z.X.Opens) (_ : IsIso (p.hom ∣_ O))
    (_ : Smooth W.π) (_ : IsProjective W.π) (_ : GeometricallyIrreducible W.π)
    (_ : IsIntegral W.X) (g : L ⟶ W.X) (_ : IsDominant g),
    Set.range (j ≫ q.hom ≫ p.hom) ⊆ (O : Set Z.X) ∧
    0 < topologicalKrullDim W.X ∧ Big (canonical W.π) ∧
    g ≫ W.π = (j ≫ q.hom ≫ p.hom) ≫ Z.π ∧
    HasAction D ((j ≫ q.hom ≫ p.hom) ≫ a) g

theorem special_diagram {A : Subalgebra qbar ℂ} [Algebra.FiniteType qbar A]
    (Z : SchFT qbar) (a : Z.X ⟶ D.U) {X V N Y : SFT (Sp A)}
    {j : X ⟶ V} {q : V ⟶ N} {p : N ⟶ Z.baseChange (Sp.map (algebraMap qbar A))}
    {g : X ⟶ Y} (hc : CoverProperties j q p g)
    (ha : HasAction D ((j ≫ q ≫ p).hom ≫ (Z.cart (Sp.map (algebraMap qbar A))).hom ≫ a) g.hom)
    {T : SchFT ℂ} [Smooth T.π] [IsIntegral T.X]
    (y : SFT.Cart (Sp.map A.val.toRingHom) T Y)
    (hd : 0 < topologicalKrullDim T.X) (hb : Big (canonical T.π))
    (U : Y.X.Opens) (hu : (U : Set Y.X).Nonempty) (hr : (U : Set Y.X) ⊆ Set.range g.hom) :
    NodeCover (D := D) Z a := by
  have hs := hc.2.2.2.2.2.2.1
  have hp := hc.2.2.2.2.2.2.2
  let α := Sp.map (algebraMap qbar A)
  let d := (j ≫ q ≫ p).hom ≫ (Z.cart α).hom ≫ a
  obtain ⟨h,hg,ha'⟩ := ha
  obtain ⟨z,hz,hf⟩ := special_action (D := D) y.pb hd hb g.hom U hu hr d h ha' hg
  obtain ⟨t,ht,ht'⟩ := recover_node (Z.cart α).pb hz
  let w : SFT.Cart z Z (Z.baseChange α) := ⟨t,ht⟩
  let x := X.cart z
  let v := V.cart z
  let n := N.cart z
  let r := Y.cart z
  let j' := x.liftMap v j
  let q' := v.liftMap n q
  let p' := n.liftMap w p
  let g' := x.liftMap r g
  obtain ⟨hj,hq,he,hp',het,hi,hs',hpY⟩ := special_chain hc x v n w r
  obtain ⟨O,ho,hiso⟩ := iso_range (j' ≫ q' ≫ p').hom p'.hom hi
  obtain ⟨W,hw,hiW,hgi,hpr,hpos,hbig,hact⟩ := hf r.pb
  let l := pullback.fst g'.hom W.ι
  let m := pullback.snd g'.hom W.ι
  have sq : IsPullback (l ≫ x.hom) m g.hom (W.ι ≫ r.hom) :=
    (IsPullback.of_hasPullback g'.hom W.ι).paste_horiz (x.comm_liftMap r g).pb
  obtain ⟨hdom,h',ha'',hg'⟩ := hact sq
  have := IsProjective.isProper (W.ι ≫ (Y.baseChange z).π)
  have : IsSFT (W.ι ≫ (Y.baseChange z).π) := by exact {}
  let P : SchFT qbar := ⟨W.toScheme,W.ι ≫ (Y.baseChange z).π⟩
  have ec : x.hom ≫ (j ≫ q ≫ p).hom = (j' ≫ q' ≫ p').hom ≫ t :=
    ((x.comm_liftMap v j).comp ((v.comm_liftMap n q).comp (n.comm_liftMap w p))).eq.symm
  have ea : (l ≫ x.hom) ≫ d = ((l ≫ j'.hom) ≫ q'.hom ≫ p'.hom) ≫ a := by
    unfold d
    rw [Category.assoc, ← Category.assoc x.hom,ec,Category.assoc,← Category.assoc t,ht']
    simp only [Category.id_comp,SFT.comp_hom,Category.assoc]
  refine ⟨_,_,_,P,l ≫ j'.hom,inferInstance,q',hq,he,p',hp',O,hiso,inferInstance,hpr,hgi,
    hiW,m,hdom,?_,hpos,hbig,?_,?_⟩
  · rintro _ ⟨u,rfl⟩
    exact ho ⟨l u,rfl⟩
  · change m ≫ W.ι ≫ (Y.baseChange z).π = ((l ≫ j'.hom) ≫ q'.hom ≫ p'.hom) ≫ Z.π
    have em : m ≫ W.ι = l ≫ g'.hom := pullback.condition.symm
    rw [← Category.assoc,em,Category.assoc,g'.over]
    simp only [Category.assoc,p'.over,q'.over,j'.over]
  · rw [← ea]
    exact ⟨h',hg',ha''⟩

#print axioms special_diagram
end
end Positive

