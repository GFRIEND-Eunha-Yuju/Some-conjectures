import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.Data.Fin.Tuple.Basic

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

noncomputable section

namespace Q473.CountBridge

universe u

variable {X B T : Scheme.{u}}

/-- The iterated pullback, together with its structural morphism. -/
def powerOver (x : X ⟶ B) : ℕ → Σ Y : Scheme.{u}, Y ⟶ B
  | 0 => ⟨B, 𝟙 B⟩
  | n + 1 => ⟨pullback (powerOver x n).2 x,
      pullback.fst (powerOver x n).2 x ≫ (powerOver x n).2⟩

def power (x : X ⟶ B) (n : ℕ) : Scheme.{u} := (powerOver x n).1

def base (x : X ⟶ B) (n : ℕ) : power x n ⟶ B := (powerOver x n).2

def forget (x : X ⟶ B) (n : ℕ) : power x (n + 1) ⟶ power x n :=
  pullback.fst (base x n) x

def last (x : X ⟶ B) (n : ℕ) : power x (n + 1) ⟶ X :=
  pullback.snd (base x n) x

@[simp] theorem forget_base (x : X ⟶ B) (n : ℕ) :
    forget x n ≫ base x n = base x (n + 1) := rfl

@[simp] theorem last_base (x : X ⟶ B) (n : ℕ) :
    last x n ≫ x = base x (n + 1) := (pullback.condition (f := base x n) (g := x)).symm

def powerStepEquiv (x : X ⟶ B) (n : ℕ) (b : T ⟶ B) :
    {a : T ⟶ power x (n + 1) // a ≫ base x (n + 1) = b} ≃
      {a : T ⟶ X // a ≫ x = b} × {a : T ⟶ power x n // a ≫ base x n = b} where
  toFun a :=
    (⟨a.1 ≫ last x n, by rw [Category.assoc, last_base, a.2]⟩,
     ⟨a.1 ≫ forget x n, by rw [Category.assoc, forget_base, a.2]⟩)
  invFun p := ⟨pullback.lift p.2.1 p.1.1 (p.2.2.trans p.1.2.symm), by
    exact (pullback.lift_fst_assoc (f := base x n) (g := x) p.2.1 p.1.1
      (p.2.2.trans p.1.2.symm) (base x n)).trans p.2.2⟩
  left_inv a := by
    apply Subtype.ext
    apply pullback.hom_ext (f := base x n) (g := x)
    · exact pullback.lift_fst _ _ _
    · exact pullback.lift_snd _ _ _
  right_inv p := by
    apply Prod.ext
    · apply Subtype.ext
      exact pullback.lift_snd _ _ _
    · apply Subtype.ext
      exact pullback.lift_fst _ _ _

/-- A point of the fibre power over a prescribed base point is a tuple of
points over the same base point. -/
def powerPointsEquiv (x : X ⟶ B) (n : ℕ) (b : T ⟶ B) :
    {a : T ⟶ power x n // a ≫ base x n = b} ≃
      (Fin n → {a : T ⟶ X // a ≫ x = b}) := by
  induction n with
  | zero =>
    refine ⟨fun _ => Fin.elim0, fun _ => ⟨b, Category.comp_id b⟩, ?_, ?_⟩
    · intro a
      apply Subtype.ext
      exact a.2.symm.trans (Category.comp_id a.1)
    · intro f
      funext i
      exact Fin.elim0 i
  | succ n ih =>
    exact (powerStepEquiv x n b).trans
      ((Equiv.prodCongr (Equiv.refl _) ih).trans
        (Fin.consEquiv (fun _ : Fin (n + 1) => {a : T ⟶ X // a ≫ x = b})))

end Q473.CountBridge
