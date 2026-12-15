import CechAtlas

open AlgebraicGeometry CategoryTheory Limits

namespace Bridge434.Cech.Datum

universe u
noncomputable section
set_option maxHeartbeats 1200000

variable {S A T V : Scheme.{u}} {D : Atlas S} {a : A ⟶ S} (d : Datum D a)

def transport (x y : T ⟶ A) (h : x ≫ a = y ≫ a) : T ⟶ D.R :=
  pullback.lift x y h ≫ d.arrow

@[simp, reassoc (attr := simp)] theorem transport_s (x y : T ⟶ A)
    (h : x ≫ a = y ≫ a) : d.transport x y h ≫ D.s = x ≫ d.obj := by
  rw [transport, Category.assoc, d.source, ← Category.assoc, p1, pullback.lift_fst]

@[simp, reassoc (attr := simp)] theorem transport_t (x y : T ⟶ A)
    (h : x ≫ a = y ≫ a) : d.transport x y h ≫ D.t = y ≫ d.obj := by
  rw [transport, Category.assoc, d.target, ← Category.assoc, p2, pullback.lift_snd]

@[simp] theorem transport_refl (x : T ⟶ A) :
    d.transport x x rfl = x ≫ d.obj ≫ D.unit := by
  have e : pullback.lift x x (show x ≫ a = x ≫ a from rfl) = x ≫ diag a := by
    apply pullback.hom_ext <;> simp [diag, pullback.lift_fst, pullback.lift_snd]
  rw [transport, e, Category.assoc, d.identity]

theorem pre_transport (g : V ⟶ T) (x y : T ⟶ A) (h : x ≫ a = y ≫ a) :
    g ≫ d.transport x y h = d.transport (g ≫ x) (g ≫ y) (by simp [h]) := by
  unfold transport
  rw [← Category.assoc]
  congr 1
  apply pullback.hom_ext <;> simp only [Category.assoc, pullback.lift_fst, pullback.lift_snd]

theorem transport_comp (x y z : T ⟶ A) (h : x ≫ a = y ≫ a) (k : y ≫ a = z ≫ a) :
    D.join (d.transport x y h) (d.transport y z k) (by simp) =
      d.transport x z (h.trans k) := by
  let f : T ⟶ triple a := pullback.lift (pullback.lift x y h) z
    (show pullback.lift x y h ≫ base a = z ≫ a by
      rw [base, ← Category.assoc, pullback.lift_fst, h, k])
  have e12 : f ≫ p12 a = pullback.lift x y h := by
    unfold f p12
    exact pullback.lift_fst ..
  have e23 : f ≫ p23 a = pullback.lift y z k := by
    apply pullback.hom_ext <;>
      simp only [p23, q2, q3, p2, Category.assoc, pullback.lift_fst, pullback.lift_snd,
        f, p12, pullback.lift_fst_assoc]
  have e13 : f ≫ p13 a = pullback.lift x z (h.trans k) := by
    apply pullback.hom_ext <;>
      simp only [p13, q1, q3, p1, Category.assoc, pullback.lift_fst, pullback.lift_snd,
        f, p12, pullback.lift_fst_assoc]
  have e := congrArg (fun r => f ≫ r) d.cocycle
  try dsimp only at e
  rw [D.pre_join] at e
  simpa only [← Category.assoc, e12, e23, e13, transport] using e

end
end Bridge434.Cech.Datum

