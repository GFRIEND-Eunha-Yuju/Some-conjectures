import CrossGaugeIso
import CechExtend
import IntegralOverlap

/-!
# Restriction is fully faithful for integral Čech presentations

An isomorphism over `X` of two restricted objects is an arrow on the pullback
of their common refinement, with specified endpoints and the Čech square.
This definition is independent of integrality and of a choice of splitting field.
For the generic point of a normal base the arrow extends uniquely because the
atlas diagonal is finite. Uniqueness on a second overlap proves the square.
-/
open AlgebraicGeometry CategoryTheory Limits OAI.NumberTheory.Transcendence
namespace Bridge434.Cech
noncomputable section
set_option maxHeartbeats 5000000
set_option synthInstance.maxSize 2200
set_option backward.isDefEq.respectTransparency false
variable {S A B X W : Scheme.{0}} {D : Atlas S}
  {a : A ⟶ S} {b : B ⟶ S} {d : Datum D a} {e : Datum D b}

/-- The common-refinement square on pairs of lifts over `X`. -/
def RelativeSquare (f : X ⟶ S) (d : Datum D a) (e : Datum D b)
    (r : pullback f (pullback.fst a b ≫ a) ⟶ D.R)
    (g : W ⟶ X) (i j : W ⟶ pullback a b)
    (hi : g ≫ f = i ≫ pullback.fst a b ≫ a) (hj : g ≫ f = j ≫ pullback.fst a b ≫ a) : Prop :=
  ∃ h₁ h₂, D.join (d.transport (i ≫ pullback.fst a b) (j ≫ pullback.fst a b)
    (by rw [Category.assoc, ← hi, Category.assoc, ← hj])) (pullback.lift g j hj ≫ r) h₁ =
    D.join (pullback.lift g i hi ≫ r) (e.transport (i ≫ pullback.snd a b) (j ≫ pullback.snd a b)
    (by rw [Category.assoc, Category.assoc, ← pullback.condition, ← hi, ← hj])) h₂

structure RelativeIso (f : X ⟶ S) (d : Datum D a) (e : Datum D b) where
  arrow : pullback f (pullback.fst a b ≫ a) ⟶ D.R
  source : arrow ≫ D.s = pullback.snd f (pullback.fst a b ≫ a) ≫ pullback.fst a b ≫ d.obj
  target : arrow ≫ D.t = pullback.snd f (pullback.fst a b ≫ a) ≫ pullback.snd a b ≫ e.obj
  natural : ∀ {V : Scheme.{0}} (g : V ⟶ X) (i j : V ⟶ pullback a b)
    (hi : g ≫ f = i ≫ pullback.fst a b ≫ a) (hj : g ≫ f = j ≫ pullback.fst a b ≫ a),
    RelativeSquare f d e arrow g i j hi hj

variable {f : X ⟶ S}

theorem relativeSquare_restrict (r : pullback a b ⟶ D.R)
    (hs : r ≫ D.s = pullback.fst a b ≫ d.obj) (ht : r ≫ D.t = pullback.snd a b ≫ e.obj)
    (g : W ⟶ X) (i j : W ⟶ pullback a b)
    (hi : g ≫ f = i ≫ pullback.fst a b ≫ a) (hj : g ≫ f = j ≫ pullback.fst a b ≫ a) :
    RelativeSquare f d e (pullback.snd f (pullback.fst a b ≫ a) ≫ r) g i j hi hj ↔
      CrossSquare d e r hs ht i j (hi.symm.trans hj) := by
  unfold RelativeSquare CrossSquare CrossLeft CrossRight
  simp only [pullback.lift_snd_assoc]
  constructor
  · rintro ⟨_,_,h⟩
    exact h
  · intro h
    exact ⟨by rw [d.transport_t, Category.assoc, Category.assoc, hs],
      by rw [e.transport_s, Category.assoc, Category.assoc, ht], h⟩

def CrossIso.restrictTo (f : X ⟶ S) (r : CrossIso d e) : RelativeIso f d e where
  arrow := pullback.snd f (pullback.fst a b ≫ a) ≫ r.arrow
  source := by rw [Category.assoc, r.source]
  target := by rw [Category.assoc, r.target]
  natural g i j hi hj := (relativeSquare_restrict r.arrow r.source r.target g i j hi hj).mpr
    (r.natural i j (hi.symm.trans hj))

variable [Etale a] [Etale b] [QuasiCompact f] [QuasiSeparated f]

/-- The naturality square is detected after restriction to the generic point. -/
theorem crossSquare_of_relative (hf : IntegralLLP f) (r : pullback a b ⟶ D.R)
    (hs : r ≫ D.s = pullback.fst a b ≫ d.obj) (ht : r ≫ D.t = pullback.snd a b ≫ e.obj)
    (hn : ∀ {V : Scheme.{0}} (g : V ⟶ X) (i j : V ⟶ pullback a b)
      (hi : g ≫ f = i ≫ pullback.fst a b ≫ a) (hj : g ≫ f = j ≫ pullback.fst a b ≫ a),
      RelativeSquare f d e (pullback.snd f (pullback.fst a b ≫ a) ≫ r) g i j hi hj)
    (i j : W ⟶ pullback a b) (h : i ≫ pullback.fst a b ≫ a = j ≫ pullback.fst a b ≫ a) :
    CrossSquare d e r hs ht i j h := by
  let q := pullback.fst a b ≫ a
  have main : CrossSquare d e r hs ht (p1 q) (p2 q) (p1_base q) := by
    unfold CrossSquare
    apply arrow_unique D.s D.t D.over (overlap_llp hf q q)
    · simp only [CrossLeft, CrossRight, Atlas.join_s, Datum.transport_s, Category.assoc, hs]
    · simp only [CrossLeft, CrossRight, Atlas.join_t, Datum.transport_t, Category.assoc, ht]
    · let u := pullback.fst f (base q)
      let v := pullback.snd f (base q)
      have hi : u ≫ f = (v ≫ p1 q) ≫ q := by rw [Category.assoc]; exact pullback.condition
      have hj : u ≫ f = (v ≫ p2 q) ≫ q := by rw [hi, Category.assoc, p1_base, Category.assoc]
      rw [crossLeft_pre, crossRight_pre]
      exact (relativeSquare_restrict r hs ht u _ _ hi hj).mp (hn u _ _ hi hj)
  let k := pullback.lift i j (show i ≫ q = j ≫ q from h)
  have hi : k ≫ p1 q = i := pullback.lift_fst _ _ _
  have hj : k ≫ p2 q = j := pullback.lift_snd _ _ _
  unfold CrossSquare at main
  have hk := congrArg (fun l => k ≫ l) main
  try dsimp only at hk
  rw [crossLeft_pre, crossRight_pre] at hk
  simpa only [CrossSquare, hi, hj] using hk

/-- Includes uniqueness of each isomorphism, even for objects with automorphisms. -/
theorem restrictTo_bijective (hf : IntegralLLP f) (d : Datum D a) (e : Datum D b) :
    Function.Bijective (CrossIso.restrictTo (d := d) (e := e) f) := by
  constructor
  · rintro ⟨r,hs,ht,hn⟩ ⟨r',hs',ht',hn'⟩ he
    have hr : r = r' := arrow_unique D.s D.t D.over (overlap_llp hf a b)
      (hs.trans hs'.symm) (ht.trans ht'.symm) (congrArg RelativeIso.arrow he)
    cases hr
    rfl
  · rintro ⟨v,vs,vt,vn⟩
    obtain ⟨r,⟨hr,hs,ht⟩,_⟩ := arrow_extend D.s D.t D.over (overlap_llp hf a b)
      (pullback.fst a b ≫ d.obj) (pullback.snd a b ≫ e.obj)
      (by rw [Category.assoc, Category.assoc, d.over, e.over, pullback.condition]) v vs vt
    subst v
    exact ⟨⟨r,hs,ht,fun i j h => crossSquare_of_relative hf r hs ht vn i j h⟩,rfl⟩

def genericIsoEquiv (hf : IntegralLLP f) (d : Datum D a) (e : Datum D b) :
    CrossIso d e ≃ RelativeIso f d e :=
  Equiv.ofBijective _ (restrictTo_bijective hf d e)

#print axioms restrictTo_bijective
#print axioms genericIsoEquiv
end
end Bridge434.Cech
