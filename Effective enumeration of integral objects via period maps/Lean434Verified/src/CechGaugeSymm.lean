import CechGauge
import CechDivision

open AlgebraicGeometry CategoryTheory
namespace Bridge434.Cech.Twist
noncomputable section
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
variable {S : Scheme.{0}} {D : Atlas S} [GroupoidLaws D]
  {K M : Type} [Field K] [Field M] [Algebra K M]
  {x : Spec (CommRingCat.of M) ⟶ D.U} {c d : Twist K D x}

private theorem inverse_square {T : Scheme.{0}} (p q r s : T ⟶ D.R)
    (hp : p ≫ D.t = q ≫ D.s) (hr : r ≫ D.t = s ≫ D.s)
    (e : D.join p q hp = D.join r s hr)
    (hs : p ≫ D.s = r ≫ D.s) (ht : q ≫ D.t = s ≫ D.t) :
    D.join (p ≫ D.inv) r (by simp [hs]) = D.join q (s ≫ D.inv) (by simp [ht]) := by
  refine Eq.trans (join_divide (D := D) (D.join (p ≫ D.inv) r (by simp [hs]))
    s (by simp [hr])).symm ?_
  change _ = D.divide q s ht
  refine Atlas.divide_congr (D := D) ?_ rfl
  refine Eq.trans (GroupoidLaws.assoc (D := D) (p ≫ D.inv) r s (by simp [hs]) hr) ?_
  have H : D.join (p ≫ D.inv) (D.join p q hp) (by simp) = q := by
    refine Eq.trans (GroupoidLaws.assoc (D := D) (p ≫ D.inv) p q (by simp) hp).symm ?_
    refine Eq.trans ?_ (GroupoidLaws.left (D := D) q)
    congr 1
    rw [GroupoidLaws.inverse', ← Category.assoc, hp, Category.assoc]
  refine Eq.trans ?_ H
  congr 1 <;> exact e.symm

theorem Gauge.symm (h : c.Gauge d) : d.Gauge c := by
  obtain ⟨r, hs, ht, he⟩ := h
  refine ⟨r ≫ D.inv, by simp [ht], by simp [hs], fun σ => ?_⟩
  refine Eq.trans ?_ (inverse_square (D := D)
    (Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ r) (d.arrow σ) (c.arrow σ) r
    (by rw [Category.assoc, ht, d.source]) (by rw [c.target, hs]) (he σ)
    (by rw [Category.assoc, hs, c.source]) (by rw [d.target, ht]))
  congr 1 <;> exact (Category.assoc _ _ _).symm

#print axioms Gauge.symm
end
end Bridge434.Cech.Twist
