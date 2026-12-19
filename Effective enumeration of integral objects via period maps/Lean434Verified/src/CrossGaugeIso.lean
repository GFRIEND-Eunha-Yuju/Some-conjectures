import CechTransport
import CechTorsor

open AlgebraicGeometry CategoryTheory Limits
namespace Bridge434.Cech
noncomputable section
set_option maxHeartbeats 5000000
set_option synthInstance.maxSize 2000
set_option backward.isDefEq.respectTransparency false

variable {S A B W V : Scheme.{0}} {D : Atlas S} {a : A ⟶ S} {b : B ⟶ S}

def CrossLeft (d : Datum D a) (e : Datum D b) (r : pullback a b ⟶ D.R)
    (hs : r ≫ D.s = pullback.fst a b ≫ d.obj)
    (ht : r ≫ D.t = pullback.snd a b ≫ e.obj)
    (i j : W ⟶ pullback a b)
    (h : i ≫ pullback.fst a b ≫ a = j ≫ pullback.fst a b ≫ a) : W ⟶ D.R :=
  D.join (d.transport (i ≫ pullback.fst a b) (j ≫ pullback.fst a b)
    (by rw [Category.assoc, h, Category.assoc])) (j ≫ r)
    (by rw [d.transport_t, Category.assoc, Category.assoc, hs])

def CrossRight (d : Datum D a) (e : Datum D b) (r : pullback a b ⟶ D.R)
    (hs : r ≫ D.s = pullback.fst a b ≫ d.obj)
    (ht : r ≫ D.t = pullback.snd a b ≫ e.obj)
    (i j : W ⟶ pullback a b)
    (h : i ≫ pullback.fst a b ≫ a = j ≫ pullback.fst a b ≫ a) : W ⟶ D.R :=
  D.join (i ≫ r) (e.transport (i ≫ pullback.snd a b) (j ≫ pullback.snd a b)
    (by rw [Category.assoc, Category.assoc, ← pullback.condition, h]))
    (by rw [e.transport_s, Category.assoc, Category.assoc, ht])

def CrossSquare (d : Datum D a) (e : Datum D b) (r : pullback a b ⟶ D.R)
    (hs : r ≫ D.s = pullback.fst a b ≫ d.obj)
    (ht : r ≫ D.t = pullback.snd a b ≫ e.obj)
    (i j : W ⟶ pullback a b)
    (h : i ≫ pullback.fst a b ≫ a = j ≫ pullback.fst a b ≫ a) : Prop :=
  CrossLeft d e r hs ht i j h = CrossRight d e r hs ht i j h

structure CrossIso (d : Datum D a) (e : Datum D b) where
  arrow : pullback a b ⟶ D.R
  source : arrow ≫ D.s = pullback.fst a b ≫ d.obj
  target : arrow ≫ D.t = pullback.snd a b ≫ e.obj
  natural : ∀ {W : Scheme.{0}} (i j : W ⟶ pullback a b)
    (h : i ≫ pullback.fst a b ≫ a = j ≫ pullback.fst a b ≫ a),
    CrossSquare d e arrow source target i j h

theorem crossLeft_pre (d : Datum D a) (e : Datum D b) (r : pullback a b ⟶ D.R)
    (hs : r ≫ D.s = pullback.fst a b ≫ d.obj)
    (ht : r ≫ D.t = pullback.snd a b ≫ e.obj)
    (i j : W ⟶ pullback a b)
    (h : i ≫ pullback.fst a b ≫ a = j ≫ pullback.fst a b ≫ a) (k : V ⟶ W) :
    k ≫ CrossLeft d e r hs ht i j h =
      CrossLeft d e r hs ht (k ≫ i) (k ≫ j) (by rw [Category.assoc,h,Category.assoc]) := by
  unfold CrossLeft
  rw [D.pre_join]
  apply Datum.join_congr
  · rw [d.pre_transport]
    simp only [Category.assoc]
  · exact (Category.assoc _ _ _).symm

theorem crossRight_pre (d : Datum D a) (e : Datum D b) (r : pullback a b ⟶ D.R)
    (hs : r ≫ D.s = pullback.fst a b ≫ d.obj)
    (ht : r ≫ D.t = pullback.snd a b ≫ e.obj)
    (i j : W ⟶ pullback a b)
    (h : i ≫ pullback.fst a b ≫ a = j ≫ pullback.fst a b ≫ a) (k : V ⟶ W) :
    k ≫ CrossRight d e r hs ht i j h =
      CrossRight d e r hs ht (k ≫ i) (k ≫ j) (by rw [Category.assoc,h,Category.assoc]) := by
  unfold CrossRight
  rw [D.pre_join]
  apply Datum.join_congr
  · exact (Category.assoc _ _ _).symm
  · rw [e.pre_transport]
    simp only [Category.assoc]

#print axioms crossLeft_pre
#print axioms crossRight_pre
end
end Bridge434.Cech
