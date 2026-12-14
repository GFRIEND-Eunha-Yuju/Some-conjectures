import Mathlib
import Q476.AlgoArithmetic
import Q476.GeomDescendedWitness
import Q476.GeomFiniteWitness

/-! Arithmetic data from geometric polynomial identities.
A single bound for the finite projection family is chosen before any
point is evaluated. The finitely many exceptional returning pairs do not
need to lie in any of the polynomial charts. -/

namespace Q476.GeomArithmeticBridge

open Algo GeomPointwise

variable {K L : Type*} [Field K] [NumberField K] [Field L]
    {d : ℕ} {T U : Type*} [Finite T] [Finite U]

abbrev Vector (L : Type*) [Field L] (d n : ℕ) :=
  Fin d → MvPolynomial (Sigma (fun _ : Fin n => Fin d) ⊕ Fin d) L

/-- A member of a finite family is nonzero at the point and satisfies
the pure-power cross equations in the geometric overfield. -/
def Detects {n : ℕ} (φ : K →+* L) (P : T → Vector L d n) (q : ℕ)
    (x : Fin n → Fin d → K) (y : Fin d → K) : Prop :=
  ∃ t : T,
    (fun j => MvPolynomial.eval
      (φ ∘ GeomLocal.coordinates (D := fun _ => Fin d) x y) (P t j)) ≠ 0 ∧
    ∀ i j, MvPolynomial.eval
      (φ ∘ GeomLocal.coordinates (D := fun _ => Fin d) x y) (P t i) * φ (y j) ^ q =
      MvPolynomial.eval
      (φ ∘ GeomLocal.coordinates (D := fun _ => Fin d) x y) (P t j) * φ (y i) ^ q

variable [DecidableEq K] [DecidableEq L] [CharZero L] [Encodable L] [IsAlgClosed L]
    [TopologicalSpace (NormalPoint L d)] [T1Space (NormalPoint L d)]

/-- The uniform constants apply to all surface inputs witnessed by these
two families, independent of a choice of starting point. -/
theorem certificates (φ : K →+* L) (k b degree m l : ℕ) (hm : 0 < m) (hl : 0 < l)
    (P : T → Vector L d 2) (Q : U → Vector L d 1)
    (hP : ∀ t j, GeomLocal.HasDegrees (D := fun _ : Fin 2 => Fin d)
      (P t j) m ![b,1])
    (hQ : ∀ t j, GeomLocal.HasDegrees (D := fun _ : Fin 1 => Fin d)
      (Q t j) l ![b ^ (degree+1) * degree + 1])
    (isolated : Set ((Fin d → L) × (Fin d → L))) (finite : isolated.Finite) :
    ∃ A B : ℕ, 1 ≤ A ∧ 1 ≤ B ∧
      ∀ (a : ProjectiveInput K d) (_ : a.b = b) (_ : a.degree = degree)
        (_ : A ≤ a.tripleCoeff) (_ : B ≤ a.pairCoeff)
        {s : ℕ} {components : Fin s → DNF (Fin d) L}
        (g : ComponentLoci φ a.charts k components),
        mapNormal φ a.P ∈ g.surface →
        (∀ p q, mapNormal φ p ∈ g.surface → projectiveStep a.charts p = some q →
          mapNormal φ q ∈ g.surface) →
        (∀ p, mapNormal φ p ∈ g.surface → a.atlas.numerical.exceptional p = true →
          ∃ c, DNF.Holds (components c) (mapNormal φ p).val) →
        (∀ p q r, mapNormal φ p ∈ g.surface →
          partialIterate (projectiveStep a.charts) k p = some q →
          partialIterate (projectiveStep a.charts) k q = some r →
          ¬ (a.atlas.numerical.exceptional p = true) →
          Detects φ P (m * (4*b+2+1)) ![p.val,r.val] q.val) →
        (∀ p q, mapNormal φ p ∈ g.surface →
          partialIterate (projectiveStep a.charts) (k*(degree+1)) p = some q →
          a.atlas.numerical.exceptional q = true →
          (φ ∘ p.val, φ ∘ q.val) ∉ isolated →
          Detects φ Q (l * (1+1)) ![p.val] q.val) →
        a.Certificates k g := by
  obtain ⟨A, hA, triple⟩ := GeomDescendedWitness.uniform_witness φ P m (4*b+2)
    ![b,1] hP
  obtain ⟨B, _, pair⟩ := GeomDescendedWitness.uniform_witness φ Q l 1
    ![b ^ (degree+1) * degree + 1] hQ
  obtain ⟨C, hC, _, whole⟩ := GeomFiniteWitness.finite_exceptional_pairs_map φ
    isolated finite l (b ^ (degree+1) * degree + 1) B
  refine ⟨A, C, hA, hC, ?_⟩
  intro a hb hd htr hpa s components g start stable cover ht hp
  refine ⟨start, stable, cover, ⟨m, hm, ?_⟩, ⟨l, hl, ?_⟩⟩
  · intro p q r hstart hq hr outside
    rw [hb]
    exact (triple _ _ (ht p q r hstart hq hr outside)).mono (Nat.cast_le.mpr htr)
  · intro p q hstart hq inside
    rw [hd] at hq
    rw [hb, hd]
    exact (whole p.val q.val (normalPoint_ne_zero p) (normalPoint_ne_zero q)
      (fun good => pair _ _ (hp p q hstart hq inside good))).mono (Nat.cast_le.mpr hpa)

end Q476.GeomArithmeticBridge
