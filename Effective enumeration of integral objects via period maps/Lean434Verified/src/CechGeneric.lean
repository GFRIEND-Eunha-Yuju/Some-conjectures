import CechUnique
import CechTorsor

open AlgebraicGeometry CategoryTheory Limits OAI.NumberTheory.Transcendence

namespace Bridge434.Cech
universe u
noncomputable section
set_option maxHeartbeats 2400000
variable {S A T X : Scheme.{u}} {D : Atlas S} {a : A ⟶ S} {f : X ⟶ S}
  (d : GenericDatum D f a) (e : Datum D a)

def GenericDatum.transition (u : T ⟶ X) (x y : T ⟶ A)
    (hx : u ≫ f = x ≫ a) (hy : u ≫ f = y ≫ a) : T ⟶ D.R :=
  pullback.lift u (pullback.lift x y (hx.symm.trans hy))
    (by rw [base, ← Category.assoc, pullback.lift_fst, hx]) ≫ d.arrow

theorem recover_transport (he : pullback.snd f (base a) ≫ e.arrow = d.arrow)
    (u : T ⟶ X) (x y : T ⟶ A) (hx : u ≫ f = x ≫ a) (hy : u ≫ f = y ≫ a) :
    e.transport x y (hx.symm.trans hy) = d.transition u x y hx hy := by
  unfold GenericDatum.transition Datum.transport
  rw [← he, ← Category.assoc, pullback.lift_snd]

/-- A generic section tested against every local lift of the original cover. -/
structure GenericDatum.Frame (b : T ⟶ X) where
  val : ∀ {V : Scheme.{u}} (g : V ⟶ T) (x : V ⟶ A), g ≫ b ≫ f = x ≫ a → (V ⟶ D.R)
  target : ∀ {V : Scheme.{u}} (g : V ⟶ T) (x : V ⟶ A) (h : g ≫ b ≫ f = x ≫ a),
    val g x h ≫ D.t = x ≫ d.obj
  natural : ∀ {V W : Scheme.{u}} (k : W ⟶ V) (g : V ⟶ T) (x : V ⟶ A)
    (h : g ≫ b ≫ f = x ≫ a), k ≫ val g x h = val (k ≫ g) (k ≫ x) (by simp [h])
  changeLift : ∀ {V : Scheme.{u}} (g : V ⟶ T) (x y : V ⟶ A)
    (h : g ≫ b ≫ f = x ≫ a) (j : g ≫ b ≫ f = y ≫ a),
    ∃ k, D.join (val g x h) (d.transition (g ≫ b) x y
      (by rw [Category.assoc, h]) (by rw [Category.assoc, j])) k = val g y j

def genericEquiv (ho : e.obj = d.obj) (he : pullback.snd f (base a) ≫ e.arrow = d.arrow)
    (b : T ⟶ X) : e.Frame (b ≫ f) ≃ d.Frame b where
  toFun F := {
    val := F.val
    target := fun g x h => by rw [F.target, ho]
    natural := F.natural
    changeLift := by
      intro V g x y h j
      rw [← recover_transport d e he]
      exact ⟨_, F.changeLift g x y h j⟩ }
  invFun G := {
    val := G.val
    target := fun g x h => by rw [G.target, ho]
    natural := G.natural
    changeLift := by
      intro V g x y h j
      have t := G.changeLift g x y h j
      rw [← recover_transport d e he] at t
      obtain ⟨k, hk⟩ := t
      exact hk }
  left_inv _ := rfl
  right_inv _ := rfl

#print axioms genericEquiv
end
end Bridge434.Cech
