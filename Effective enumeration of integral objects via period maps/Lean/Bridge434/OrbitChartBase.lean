import CechAtlas

open AlgebraicGeometry CategoryTheory Bridge434.Cech
namespace OrbitChart
variable {W S : Scheme.{0}} {D : Atlas S} {n : ℕ}

def Rel (x y : W ⟶ D.U) : Prop :=
  ∃ r : W ⟶ D.R, r ≫ D.s = x ∧ r ≫ D.t = y

def First (z : Fin n → (W ⟶ D.U)) (i : Fin n) : Prop :=
  ∀ j, Rel (D := D) (z j) (z i) → i ≤ j

theorem rel_refl (x : W ⟶ D.U) : Rel (D := D) x x :=
  ⟨x ≫ D.unit, by simp, by simp⟩

theorem rel_symm {x y : W ⟶ D.U} (h : Rel (D := D) x y) : Rel (D := D) y x := by
  obtain ⟨r, hs, ht⟩ := h
  exact ⟨r ≫ D.inv, by rw [Category.assoc, D.inv_s, ht], by rw [Category.assoc, D.inv_t, hs]⟩

theorem rel_trans {x y z : W ⟶ D.U} (h : Rel (D := D) x y) (k : Rel (D := D) y z) :
    Rel (D := D) x z := by
  obtain ⟨r, hs, ht⟩ := h
  obtain ⟨u, hu, hv⟩ := k
  exact ⟨D.join r u (ht.trans hu.symm), by rw [Atlas.join_s, hs], by rw [Atlas.join_t, hv]⟩

theorem rel_equivalence : Equivalence (Rel (W := W) (D := D)) :=
  ⟨rel_refl (D := D), fun h => rel_symm (D := D) h,
    fun h k => rel_trans (D := D) h k⟩

#print axioms rel_equivalence
end OrbitChart
