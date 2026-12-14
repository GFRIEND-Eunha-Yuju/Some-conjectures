import Q475.Variety

noncomputable section

namespace Q475

variable {n : ℕ}

def evalPoint (p : Point n) (P : MvPolynomial (Fin n ⊕ Fin n) ℂ) : ℂ :=
  MvPolynomial.aeval (Sum.elim p.1 p.2) P

def TorusClosed (V : Set (Point n)) : Prop :=
  ∃ F : Finset (MvPolynomial (Fin n ⊕ Fin n) ℂ),
    ∀ p : Point n, p ∈ V ↔ (∀ i, p.2 i ≠ 0) ∧ ∀ P ∈ F, evalPoint p P = 0

def addForm (u : Fin n → ℤ) (x : Fin n → ℂ) : ℂ :=
  ∑ i, (u i : ℂ) * x i

def AddFree (V : Set (Point n)) : Prop :=
  ∀ u : Fin n → ℤ, u ≠ 0 → ∀ c : ℂ, ∃ p : V, addForm u p.val.1 ≠ c

/-- Coordinate algebra of the image by the indicated integer rows. Taking
their integral combinations includes every Laurent monomial on that image. -/
def rowCoord (V : Set (Point n)) {m : ℕ} (A : Fin m → Fin n → ℤ) :
    Subalgebra ℂ (V → ℂ) :=
  Algebra.adjoin ℂ
    ((fun u => fun p : V => addForm u p.val.1) '' Submodule.span ℤ (Set.range A) ∪
     (fun u => fun p : V => character u p.val.2) '' Submodule.span ℤ (Set.range A))

def RowDimGE (V : Set (Point n)) {m : ℕ} (A : Fin m → Fin n → ℤ) (d : ℕ) : Prop :=
  ∃ g : Fin d → V → ℂ, (∀ i, g i ∈ rowCoord V A) ∧ AlgebraicIndependent ℂ g

def Rotund (V : Set (Point n)) : Prop :=
  ∀ (m : ℕ) (A : Fin m → Fin n → ℤ), LinearIndependent ℤ A → RowDimGE V A m

def StrictRotund (V : Set (Point n)) : Prop :=
  ∀ (m : ℕ) (A : Fin m → Fin n → ℤ), 0 < m → m < n →
    LinearIndependent ℤ A → RowDimGE V A (m+1)

def EAC : Prop :=
  ∀ {n : ℕ} (V : Set (Point n)), Toric V → TorusClosed V → Irred V →
    AddFree V → MultFree V → Rotund V → ∃ x, graph x ∈ V

def tailPoint (p : Point (n+1)) : Point n :=
  (fun i => p.1 i.succ, fun i => p.2 i.succ)

/-- Rabinovich extension with the new coordinates constrained by y₀ = x₀ f. -/
def rab (V : Set (Point n)) (f : V → ℂ) : Set (Point (n+1)) :=
  {p | ∃ h : tailPoint p ∈ V, p.2 0 ≠ 0 ∧ p.2 0 = p.1 0 * f ⟨tailPoint p, h⟩}

def rabProj (V : Set (Point n)) (f : V → ℂ) (p : rab V f) : V :=
  ⟨tailPoint p.val, p.property.choose⟩

end Q475
