import Q472.Presentation.Reduction
import Q472.Presentation.Matrices

/-!
Executable enumeration of the surviving matrix instances and conversion
of witnesses to the original two times. A singleton branch has stride zero.
-/

namespace Q472.Presentation

structure MatInstance (r : ℕ) where
  A : Matrix (Fin r) (Fin r) ℤ
  B : Matrix (Fin r) (Fin r) ℤ
  x : Fin r → ℤ
  y : Fin r → ℤ

def MatInstance.Hit {r : ℕ} (c : MatInstance r) (k l : ℕ) : Prop :=
  (c.A ^ k).mulVec c.x = (c.B ^ l).mulVec c.y

structure Job (r : ℕ) where
  problem : MatInstance r
  leftOffset : ℕ
  leftStride : ℕ
  rightOffset : ℕ
  rightStride : ℕ

def Job.leftTime {r : ℕ} (c : Job r) (k : ℕ) := c.leftOffset + c.leftStride * k
def Job.rightTime {r : ℕ} (c : Job r) (l : ℕ) := c.rightOffset + c.rightStride * l

namespace Jobs

open Q472.Geometry Q472.Geometry.Reduction

variable {G : Type*} [AddCommGroup G] [DecidableEq G] {s : ℕ}
variable (f : (Fin s → ℤ) →+ G) (P : Projection f)
variable (a b : Orbit P.project (Modulus.reduce P.modulus P.positive))

def single (i : Fin (schedule a).size) (j : Fin (schedule b).size) : Job (s+1) :=
  let d := Periodic.step (schedule a).cut (schedule a).size i.val
  let e := Periodic.step (schedule b).cut (schedule b).size j.val
  ⟨⟨Matrices.matrix (Affine.branch a.linear a.translation d),
     Matrices.matrix (Affine.branch b.linear b.translation e),
     Matrices.pack ((Affine.step a.linear a.translation)^[i.val] (P.project a.initial), 1),
     Matrices.pack ((Affine.step b.linear b.translation)^[j.val] (P.project b.initial), 1)⟩,
     i.val, d, j.val, e⟩

theorem single_hit (i : Fin (schedule a).size) (j : Fin (schedule b).size) (k l : ℕ) :
    (single f P a b i j).problem.Hit k l ↔
      lifted (schedule a) i k = lifted (schedule b) j l := by
  simp only [MatInstance.Hit, single, Matrices.iterate_matrix]
  exact Matrices.pack_injective.eq_iff

def sameLabel (i : Fin (schedule a).size) (j : Fin (schedule b).size) : Bool :=
  decide (Descent.label f P.project (label (schedule a) i) =
    Descent.label f P.project (label (schedule b) j))

def enumerate : List (Job (s+1)) :=
  (List.finRange (schedule a).size).flatMap fun i =>
    ((List.finRange (schedule b).size).filter (sameLabel f P a b i)).map (single f P a b i)

theorem mem_enumerate (c : Job (s+1)) :
    c ∈ enumerate f P a b ↔ ∃ i : Fin (schedule a).size, ∃ j : Fin (schedule b).size,
      Descent.label f P.project (label (schedule a) i) =
        Descent.label f P.project (label (schedule b) j) ∧
      single f P a b i j = c := by
  simp [enumerate, sameLabel]

theorem hit_times (n m : ℕ) :
    f (a.advance^[n] a.initial) = f (b.advance^[m] b.initial) ↔
    ∃ c ∈ enumerate f P a b, ∃ k l : ℕ,
      c.problem.Hit k l ∧ n = c.leftTime k ∧ m = c.rightTime l := by
  have h := Labelled.point_eq_iff f (Descent.label (D := P.modulus) f P.project)
    (Descent.labelled_eq_iff P.modulus P.positive f P.project P.detects P.idem)
    (schedule a) (schedule b)
  constructor
  · intro heq
    obtain ⟨i, k, hn⟩ := (schedule a).covers n
    obtain ⟨j, l, hm⟩ := (schedule b).covers m
    rw [hn, hm] at heq
    obtain ⟨hl, hv⟩ := (h i j k l).mp heq
    exact ⟨single f P a b i j, (mem_enumerate f P a b _).mpr ⟨i,j,hl,rfl⟩,
      k, l, (single_hit f P a b i j k l).mpr hv, hn, hm⟩
  · rintro ⟨c, hc, k, l, hv, rfl, rfl⟩
    obtain ⟨i, j, hl, rfl⟩ := (mem_enumerate f P a b c).mp hc
    exact (h i j k l).mpr ⟨hl, (single_hit f P a b i j k l).mp hv⟩

end Jobs
end Q472.Presentation
