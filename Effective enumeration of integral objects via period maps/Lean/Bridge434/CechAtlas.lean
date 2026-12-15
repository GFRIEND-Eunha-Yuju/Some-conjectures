import CechIndex
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.Etale

open AlgebraicGeometry CategoryTheory Limits

namespace Bridge434.Cech

universe u
noncomputable section
set_option maxHeartbeats 1200000

structure Atlas (S : Scheme.{u}) where
  U : Scheme.{u}
  R : Scheme.{u}
  p : U ⟶ S
  s : R ⟶ U
  t : R ⟶ U
  over : s ≫ p = t ≫ p
  finite : IsFinite (pullback.lift s t over)
  sourceEtale : Etale s
  targetEtale : Etale t
  unit : U ⟶ R
  inv : R ⟶ R
  unit_s : unit ≫ s = 𝟙 U
  unit_t : unit ≫ t = 𝟙 U
  inv_s : inv ≫ s = t
  inv_t : inv ≫ t = s
  mul : pullback t s ⟶ R
  mul_s : mul ≫ s = pullback.fst t s ≫ s
  mul_t : mul ≫ t = pullback.snd t s ≫ t

attribute [instance] Atlas.finite Atlas.sourceEtale Atlas.targetEtale
attribute [reassoc (attr := simp)] Atlas.unit_s Atlas.unit_t Atlas.inv_s Atlas.inv_t

variable {S T V A : Scheme.{u}} (D : Atlas S)

def Atlas.join (a b : T ⟶ D.R) (h : a ≫ D.t = b ≫ D.s) : T ⟶ D.R :=
  pullback.lift a b h ≫ D.mul

@[reassoc (attr := simp)] theorem Atlas.join_s (a b : T ⟶ D.R)
    (h : a ≫ D.t = b ≫ D.s) : D.join a b h ≫ D.s = a ≫ D.s := by
  rw [Atlas.join, Category.assoc, D.mul_s, ← Category.assoc, pullback.lift_fst]

@[reassoc (attr := simp)] theorem Atlas.join_t (a b : T ⟶ D.R)
    (h : a ≫ D.t = b ≫ D.s) : D.join a b h ≫ D.t = b ≫ D.t := by
  rw [Atlas.join, Category.assoc, D.mul_t, ← Category.assoc, pullback.lift_snd]

theorem Atlas.pre_join (g : V ⟶ T) (a b : T ⟶ D.R)
    (h : a ≫ D.t = b ≫ D.s) :
    g ≫ D.join a b h = D.join (g ≫ a) (g ≫ b) (by simp [h]) := by
  unfold Atlas.join
  rw [← Category.assoc]
  congr 1
  apply pullback.hom_ext <;> rw [Category.assoc] <;>
    simp only [pullback.lift_fst, pullback.lift_snd]

class GroupoidLaws : Prop where
  left {T : Scheme.{u}} (a : T ⟶ D.R) : D.join (a ≫ D.s ≫ D.unit) a (by simp) = a
  right {T : Scheme.{u}} (a : T ⟶ D.R) : D.join a (a ≫ D.t ≫ D.unit) (by simp) = a
  inverse {T : Scheme.{u}} (a : T ⟶ D.R) : D.join a (a ≫ D.inv) (by simp) = a ≫ D.s ≫ D.unit
  inverse' {T : Scheme.{u}} (a : T ⟶ D.R) : D.join (a ≫ D.inv) a (by simp) = a ≫ D.t ≫ D.unit
  assoc {T : Scheme.{u}} (a b c : T ⟶ D.R) (h : a ≫ D.t = b ≫ D.s) (k : b ≫ D.t = c ≫ D.s) :
    D.join (D.join a b h) c (by simp [k]) = D.join a (D.join b c k) (by simp [h])

structure Datum (a : A ⟶ S) where
  obj : A ⟶ D.U
  over : obj ≫ D.p = a
  arrow : pair a ⟶ D.R
  source : arrow ≫ D.s = p1 a ≫ obj
  target : arrow ≫ D.t = p2 a ≫ obj
  identity : diag a ≫ arrow = obj ≫ D.unit
  cocycle : D.join (p12 a ≫ arrow) (p23 a ≫ arrow)
    (by rw [Category.assoc, Category.assoc, source, target,
      p12_p2_assoc, p23_p1_assoc]) = p13 a ≫ arrow

end
end Bridge434.Cech
