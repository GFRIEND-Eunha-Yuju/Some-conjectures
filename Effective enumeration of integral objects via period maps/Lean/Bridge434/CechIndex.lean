import IntegralOverlap

open AlgebraicGeometry CategoryTheory Limits

namespace Bridge434.Cech

universe u

noncomputable section

variable {A S : Scheme.{u}} (a : A ⟶ S)

abbrev pair := pullback a a
abbrev base : pair a ⟶ S := pullback.fst a a ≫ a
abbrev triple := pullback (base a) a

def p1 : pair a ⟶ A := pullback.fst a a
def p2 : pair a ⟶ A := pullback.snd a a

def p12 : triple a ⟶ pair a := pullback.fst (base a) a
def q1 : triple a ⟶ A := p12 a ≫ p1 a
def q2 : triple a ⟶ A := p12 a ≫ p2 a
def q3 : triple a ⟶ A := pullback.snd (base a) a

@[reassoc] theorem p1_base : p1 a ≫ a = p2 a ≫ a :=
  pullback.condition

@[reassoc] theorem q1_base : q1 a ≫ a = q3 a ≫ a := by
  rw [q1, Category.assoc]
  change pullback.fst (base a) a ≫ base a = pullback.snd (base a) a ≫ a
  exact pullback.condition

@[reassoc] theorem q2_base : q2 a ≫ a = q3 a ≫ a := by
  rw [q2, Category.assoc, ← p1_base, ← Category.assoc]
  exact q1_base a

def p23 : triple a ⟶ pair a := pullback.lift (q2 a) (q3 a) (q2_base a)
def p13 : triple a ⟶ pair a := pullback.lift (q1 a) (q3 a) (q1_base a)
def diag : A ⟶ pair a := pullback.diagonal a

@[simp, reassoc] theorem p12_p1 : p12 a ≫ p1 a = q1 a := rfl
@[simp, reassoc] theorem p12_p2 : p12 a ≫ p2 a = q2 a := rfl
@[simp, reassoc] theorem p23_p1 : p23 a ≫ p1 a = q2 a := by
  exact pullback.lift_fst ..
@[simp, reassoc] theorem p23_p2 : p23 a ≫ p2 a = q3 a := by
  exact pullback.lift_snd ..
@[simp, reassoc] theorem p13_p1 : p13 a ≫ p1 a = q1 a := by
  exact pullback.lift_fst ..
@[simp, reassoc] theorem p13_p2 : p13 a ≫ p2 a = q3 a := by
  exact pullback.lift_snd ..
@[simp, reassoc] theorem diag_p1 : diag a ≫ p1 a = 𝟙 A := by
  simp [diag, p1]
@[simp, reassoc] theorem diag_p2 : diag a ≫ p2 a = 𝟙 A := by
  simp [diag, p2]

end

end Bridge434.Cech
