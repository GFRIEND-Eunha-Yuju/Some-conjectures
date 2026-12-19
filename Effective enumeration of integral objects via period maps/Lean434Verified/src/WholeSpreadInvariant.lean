import WholeSpreadEquivariant
import WholeOpenAction
import WholeOpenImage

/-! # Simultaneous spread of transport on the domain and its invariant map

The open domain is presented by a morphism j into the whole cover. We
first spread the transport on this domain *over* the chosen operator on the
cover, then compare the two values of g over the parameter scheme. Neither
step assumes that the apex projects onto any of the intermediate models. -/
open AlgebraicGeometry CategoryTheory Limits Filter Bridge434.Cech
open OAI.NumberTheory.Transcendence.Spread
namespace Positive.Whole
noncomputable section
set_option maxHeartbeats 4500000
set_option synthInstance.maxSize 4800
set_option backward.isDefEq.respectTransparency false
variable {S : Scheme.{0}} {D : Atlas S}

/-- Transport of the open domain along the actual operator on the cover,
and invariance of its map, as two universal equations. -/
def WindowOperator {V X Y : Scheme.{0}} {a : V ⟶ D.U}
    (m : pullback D.t a ⟶ V) (j : X ⟶ V) (g : X ⟶ Y) : Prop :=
  ∃ l : pullback D.t (j ≫ a) ⟶ X,
    l ≫ j = actionPullbackMap D.t a j rfl ≫ m ∧ l ≫ g = pullback.snd D.t (j ≫ a) ≫ g

namespace WindowOperator
variable {V X Y B : Scheme.{0}} {a : V ⟶ D.U} {π : V ⟶ B} {A : AtlasAction D a π}
  {U : V.Opens} {j : X ⟶ V} {g : X ⟶ Y}

theorem of_invariant (hU : A.Saturated U) {f : U.toScheme ⟶ Y} (hf : A.Invariant U f) :
    WindowOperator A.act U.ι f :=
  ⟨_,A.openTransport_ι hU,(A.invariant_iff_openTransport hU f).mp hf⟩

/-- A monomorphism ensures the operator obtained by lifting transport has
the identity and composition laws, even over nonreduced test schemes. -/
theorem action [Mono j] (h : WindowOperator A.act j g) :
    ∃ H : AtlasAction D (j ≫ a) (j ≫ π), H.Equivariant A j ∧
      H.act ≫ g = pullback.snd D.t (j ≫ a) ≫ g := by
  obtain ⟨l,hl,hg⟩ := h
  have lift {P : Scheme.{0}} {r : P ⟶ D.R} {x y : P ⟶ X} :
      Carries l r x y ↔ Carries A.act r (x ≫ j) (y ≫ j) := by
    have k (e : r ≫ D.t = x ≫ j ≫ a) :
        Carries A.act r (x ≫ j) ((pullback.lift r x e ≫ l) ≫ j) := by
      rw [Category.assoc,hl,← Category.assoc]
      have h' := A.on_arrows (pullback.lift r x e ≫ actionPullbackMap D.t a j rfl)
      rw [Category.assoc,Category.assoc,actionPullbackMap_fst,actionPullbackMap_snd,
        pullback.lift_fst,pullback.lift_snd_assoc] at h'
      exact h'
    constructor
    · rintro ⟨e,rfl⟩; exact k e
    · intro hc
      have e : r ≫ D.t = x ≫ j ≫ a := by rw [← Category.assoc]; exact (A.ends hc).1
      exact ⟨e,(cancel_mono j).mp (A.unique (k e) hc)⟩
  refine ⟨⟨l,?_,?_,?_,?_⟩,?_,hg⟩
  · rw [← Category.assoc,hl,Category.assoc,A.source,actionPullbackMap_fst_assoc]
  · rw [← Category.assoc,hl,Category.assoc,A.over,actionPullbackMap_snd_assoc]
  · intro P x
    apply lift.mpr
    simpa only [Category.assoc] using A.unit (x ≫ j)
  · intro P r s x y z e h k
    exact lift.mpr (A.cocycle e (lift.mp h) (lift.mp k))
  · intro P r x y k; exact lift.mp k
end WindowOperator

namespace ActionSpread
variable {I : Type} [Preorder I] [OrderTop I] [Stages I] {X V Y B : Tower I}
  [X.Good] [QuasiCompact D.t] [QuasiSeparated D.t]
  {a : ∀ i, V.obj i ⟶ D.U} (ha : V.Natural (Tower.const I D.U) a)
  {m : ∀ i, pullback D.t (a i) ⟶ V.obj i} (hm : (arrows D ha).Natural V m)
  {j : ∀ i, X.obj i ⟶ V.obj i} (hj : X.Cartesian V j)
  {g : ∀ i, X.obj i ⟶ Y.obj i} (hg : X.Natural Y g)
  {π : ∀ i, V.obj i ⟶ B.obj i} {ρ : ∀ i, Y.obj i ⟶ B.obj i}
  (hρ : Y.Cartesian B ρ) (hfp : ∀ i, LocallyOfFinitePresentation (j i))
  (hft : ∀ i, LocallyOfFiniteType (ρ i)) (hw : ∀ i, g i ≫ ρ i = j i ≫ π i)
  (ho : ∀ i, m i ≫ π i = pullback.snd D.t (a i) ≫ π i)

include hm hj hg hρ hfp hft hw ho in
/-- A single bound for both equations on the same lift. -/
theorem eventually_window (h : WindowOperator (m ⊤) (j ⊤) (g ⊤)) :
    ∀ᶠ i in stages I, WindowOperator (m i) (j i) (g i) := by
  obtain ⟨l,hl,he⟩ := h
  have hx := hj.natural.comp ha
  have : (arrows D hx).Good := arrows_good hx
  have hk := arrows_natural_of_map hx ha hj.natural (fun _ ↦ rfl)
  obtain ⟨i,hi,h⟩ := (hj.descends_natural hfp (hk.comp hm) l hl).exists_stage
  obtain ⟨n,hn,hnj,hnt⟩ := h hi
  apply (Tower.eventually_after hi).mpr
  have hn' := hn.comp (hg.after hi)
  have hs := ((snd_cartesian hx).natural.comp hg).after hi
  have hne := (hρ.after hi).eventually_eq (fun k ↦ hft k.val) hn' hs (by
    intro k
    change (n k ≫ g k.val) ≫ ρ k.val =
      (pullback.snd D.t (j k.val ≫ a k.val) ≫ g k.val) ≫ ρ k.val
    rw [Category.assoc,Category.assoc,hw,← Category.assoc,hnj]
    simp only [Category.assoc,ho,actionPullbackMap_snd_assoc]) (by
      change n ⊤ ≫ g ⊤ = pullback.snd D.t (j ⊤ ≫ a ⊤) ≫ g ⊤
      rw [hnt]; exact he)
  exact hne.mono fun k hk ↦ ⟨n k,hnj k,hk⟩

end ActionSpread
#print axioms WindowOperator.of_invariant
#print axioms WindowOperator.action
#print axioms ActionSpread.eventually_window
end
end Positive.Whole
