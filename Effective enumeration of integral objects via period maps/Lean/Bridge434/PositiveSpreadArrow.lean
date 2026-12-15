import CechAtlas
import OAI.NumberTheory.Transcendence.Geo.Spread.Unif

open AlgebraicGeometry CategoryTheory Limits Filter Bridge434.Cech
open OAI.NumberTheory.Transcendence.Spread
namespace Positive
set_option maxHeartbeats 3500000
set_option synthInstance.maxSize 2000
set_option backward.isDefEq.respectTransparency false

section
variable {I : Type} [Preorder I] [OrderTop I] [Stages I]
  {A X Y : Tower I} [A.Good] {U : Scheme.{0}} [LocallyOfFiniteType (terminal.from U)]

theorem spread_map_with_coord
    {g : ∀ i, X.obj i ⟶ Y.obj i} (hg : X.Cartesian Y g)
    (hfp : ∀ i, LocallyOfFinitePresentation (g i))
    {a : ∀ i, X.obj i ⟶ U} (ha : X.Natural (Tower.const I U) a)
    {v : ∀ i, A.obj i ⟶ Y.obj i} (hv : A.Natural Y v)
    {w : ∀ i, A.obj i ⟶ U} (hw : A.Natural (Tower.const I U) w)
    (h : A.obj ⊤ ⟶ X.obj ⊤) (h₁ : h ≫ g ⊤ = v ⊤) (h₂ : h ≫ a ⊤ = w ⊤) :
    ∀ᶠ i in stages I, ∃ l : A.obj i ⟶ X.obj i, l ≫ g i = v i ∧ l ≫ a i = w i := by
  obtain ⟨i,hi,hd⟩ := (hg.descends_natural hfp hv h h₁).exists_stage
  obtain ⟨l,hl,hlg,hlt⟩ := hd hi
  apply (Tower.eventually_after hi).mpr
  have ht := Tower.cartesian_const (I := I) (terminal.from U)
  have he := (ht.after hi).eventually_eq
    (fun _ => inferInstanceAs (LocallyOfFiniteType (terminal.from U)))
    (hl.comp (ha.after hi)) (hw.after hi) (fun _ => terminal.hom_ext ..)
    (by change l ⊤ ≫ a ⊤ = w ⊤; rw [hlt]; exact h₂)
  exact he.mono fun j hj => ⟨l j,hlg j,hj⟩

theorem spread_arrow_tower {S : Scheme.{0}} {D : Atlas S}
    [QuasiCompact D.t] [QuasiSeparated D.t] [LocallyOfFiniteType (terminal.from D.U)]
    [X.Good] {g : ∀ i, X.obj i ⟶ Y.obj i} (hg : X.Cartesian Y g)
    (hfp : ∀ i, LocallyOfFinitePresentation (g i))
    {a : ∀ i, X.obj i ⟶ D.U} (ha : X.Natural (Tower.const I D.U) a)
    (h : pullback D.t (a ⊤) ⟶ X.obj ⊤)
    (h₁ : h ≫ g ⊤ = pullback.snd D.t (a ⊤) ≫ g ⊤)
    (h₂ : h ≫ a ⊤ = pullback.fst D.t (a ⊤) ≫ D.s) :
    ∀ᶠ i in stages I, ∃ l : pullback D.t (a i) ⟶ X.obj i,
      l ≫ g i = pullback.snd D.t (a i) ≫ g i ∧
      l ≫ a i = pullback.fst D.t (a i) ≫ D.s := by
  let P := Tower.pb (Tower.cartesian_const D.t).natural ha
  have hs : P.Cartesian X (fun i => pullback.snd D.t (a i)) :=
    Tower.Cartesian.pb_snd ha (Tower.cartesian_const D.t)
  have hp : P.Good := hs.good_of_qcqs
    (fun i => inferInstanceAs (QuasiCompact (pullback.snd D.t (a i))))
    (fun i => inferInstanceAs (QuasiSeparated (pullback.snd D.t (a i))))
  have hf : P.Natural (Tower.const I D.R) (fun i => pullback.fst D.t (a i)) :=
    Tower.natural_pb_fst (Tower.cartesian_const D.t).natural ha
  exact spread_map_with_coord (A := P) hg hfp ha (hs.natural.comp hg.natural)
    (hf.comp (Tower.cartesian_const D.s).natural) h h₁ h₂
end

theorem spread_arrow {I : Type} [Preorder I] [IsDirectedOrder I]
    {c : I} {B : Tower (WithTop I)} [B.Good]
    {X Y : ∀ i : Scope c, SFT (B.obj i.idx)} {UX : Unif B X} {UY : Unif B Y}
    {S : Scheme.{0}} {D : Atlas S} [QuasiCompact D.t] [QuasiSeparated D.t]
    [LocallyOfFiniteType (terminal.from D.U)]
    {g : ∀ i, X i ⟶ Y i} (hg : UX.Hom UY g)
    {a : ∀ i, (X i).X ⟶ D.U} (ha : UX.tower.Natural (Tower.const (Scope c) D.U) a)
    (h : pullback D.t (a ⊤) ⟶ (X ⊤).X)
    (h₁ : h ≫ (g ⊤).hom = pullback.snd D.t (a ⊤) ≫ (g ⊤).hom)
    (h₂ : h ≫ a ⊤ = pullback.fst D.t (a ⊤) ≫ D.s) :
    ∀ᶠ i in stages (Scope c), ∃ l : pullback D.t (a i) ⟶ (X i).X,
      l ≫ (g i).hom = pullback.snd D.t (a i) ≫ (g i).hom ∧
      l ≫ a i = pullback.fst D.t (a i) ≫ D.s :=
  spread_arrow_tower (D := D) hg.cartesian
    (fun i => (Unif.hom_fp i (g i) UX).toLocallyOfFinitePresentation) ha h h₁ h₂

end Positive
