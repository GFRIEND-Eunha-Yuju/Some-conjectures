import PositiveSpreadChain
import PositiveSpreadIso
import PositiveSpreadFinite

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Filter
open OAI.NumberTheory.Transcendence.Spread
namespace Positive
set_option maxHeartbeats 4500000
set_option synthInstance.maxSize 2800
set_option backward.isDefEq.respectTransparency false

def CoverProperties {B : Scheme.{0}} {X V N Z Y : SFT B}
    (j : X ⟶ V) (q : V ⟶ N) (p : N ⟶ Z) (g : X ⟶ Y) : Prop :=
  IsOpenImmersion j.hom ∧ IsFinite q.hom ∧ Etale q.hom ∧ IsFinite p.hom ∧
  Etale (j ≫ q ≫ p).hom ∧ IsIso (pullback.snd p.hom (j ≫ q ≫ p).hom) ∧
  Smooth Y.π ∧ IsProjective Y.π

theorem spread_properties {I : Type} [Preorder I] [IsDirectedOrder I] {c : I}
    {S : Tower (WithTop I)} [S.Good]
    {X V N Z Y : ∀ i : Scope c, SFT (S.obj i.idx)}
    {UX : Unif S X} {UV : Unif S V} {UN : Unif S N} {UZ : Unif S Z} {UY : Unif S Y}
    {j : ∀ i, X i ⟶ V i} {q : ∀ i, V i ⟶ N i} {p : ∀ i, N i ⟶ Z i} {g : ∀ i, X i ⟶ Y i}
    (hj : UX.Hom UV j) (hq : UV.Hom UN q) (hp : UN.Hom UZ p) (hg : UX.Hom UY g)
    (h : CoverProperties (j ⊤) (q ⊤) (p ⊤) (g ⊤)) :
    ∀ᶠ i in stages (Scope c), CoverProperties (j i) (q i) (p i) (g i) := by
  obtain ⟨hj',hq',he,hp',hf,hi,hs,hr⟩ := h
  have hcomp := hj.comp (hq.comp hp)
  filter_upwards [hj.spread @IsOpenImmersion hj',hq.spread @IsFinite hq',
    hq.spread @Etale he,hp.spread @IsFinite hp',hcomp.spread @Etale hf,
    spread_iso hcomp hp hi,UY.spread @Smooth hs,UY.spread @IsProjective hr]
    with i a b c d e f l m
  exact ⟨a,b,c,d,e,f,l,m⟩

#print axioms spread_properties
end Positive
