import EtaleFrameCard

open AlgebraicGeometry CategoryTheory Limits
namespace Bridge434.Cech
universe u
noncomputable section

variable {S T : Scheme.{u}} (D : Atlas S) (z : T ⟶ D.U)

def Atlas.AutAt := {r : T ⟶ D.R // r ≫ D.s = z ∧ r ≫ D.t = z}

namespace Atlas.AutAt

variable {D z}

def arrow (r : D.AutAt z) : T ⟶ D.R := r.val

theorem ext {r s : D.AutAt z} (h : r.arrow = s.arrow) : r = s := Subtype.ext h

instance : One (D.AutAt z) := ⟨⟨z ≫ D.unit, by simp, by simp⟩⟩
instance : Inv (D.AutAt z) :=
  ⟨fun r => ⟨r.arrow ≫ D.inv, by simp [arrow, r.property.2], by simp [arrow, r.property.1]⟩⟩
instance : Mul (D.AutAt z) :=
  ⟨fun r s => ⟨D.join r.arrow s.arrow (r.property.2.trans s.property.1.symm),
    (D.join_s r.arrow s.arrow (r.property.2.trans s.property.1.symm)).trans r.property.1,
    (D.join_t r.arrow s.arrow (r.property.2.trans s.property.1.symm)).trans s.property.2⟩⟩

private theorem join_congr {a b c d : T ⟶ D.R}
    {h : a ≫ D.t = b ≫ D.s} {k : c ≫ D.t = d ≫ D.s}
    (ha : a = c) (hb : b = d) : D.join a b h = D.join c d k := by
  subst c
  subst d
  rfl

instance [GroupoidLaws D] : Group (D.AutAt z) where
  mul_assoc r s t := ext (GroupoidLaws.assoc (D := D) r.arrow s.arrow t.arrow
    (r.property.2.trans s.property.1.symm) (s.property.2.trans t.property.1.symm))
  one_mul r := by
    apply ext
    refine Eq.trans ?_ (GroupoidLaws.left (D := D) r.arrow)
    apply join_congr (D := D)
    · change z ≫ D.unit = r.arrow ≫ D.s ≫ D.unit
      rw [← Category.assoc, show r.arrow ≫ D.s = z from r.property.1]
    · rfl
  mul_one r := by
    apply ext
    refine Eq.trans ?_ (GroupoidLaws.right (D := D) r.arrow)
    apply join_congr (D := D)
    · rfl
    · change z ≫ D.unit = r.arrow ≫ D.t ≫ D.unit
      rw [← Category.assoc, show r.arrow ≫ D.t = z from r.property.2]
  inv_mul_cancel r := by
    apply ext
    refine Eq.trans (GroupoidLaws.inverse' (D := D) r.arrow) ?_
    change r.arrow ≫ D.t ≫ D.unit = z ≫ D.unit
    rw [← Category.assoc, show r.arrow ≫ D.t = z from r.property.2]

end Atlas.AutAt
end
end Bridge434.Cech
