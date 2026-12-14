import Q472.Abelian.Atlas
import Q472.Abelian.Nullstellensatz

/-!
Projective input for the divisor tests. The algorithm uses an effective
ring of polynomial codes. Its isomorphism with the polynomial ring enters
only the termination proof.
-/
namespace Q472.Abelian
open Q472.Presentation

structure Coordinates (R S K X : Type*) [CommRing R] [CommRing S] [Field K]
    [AddCommGroup X] [Algebra K S] (d s : ℕ) where
  data : X → Projective.Data R S d s
  rational : ∀ x, Projective.Model (data x) K X
  target : ∀ x, (rational x).target = x
  coord : Fin (d + 1) → S
  ev : (Fin (d + 1) → K) → S →ₐ[K] K
  on_coord : ∀ v i, ev v (coord i) = v i
  agree : ∀ x v p, ev v p = (rational x).evAux v p
  read : (Fin d → K) → X
  read_spec : ∀ x w y, (rational x).rep w y → read w = y

namespace Coordinates

variable {R S K X : Type*} [CommRing R] [CommRing S] [Field K]
    [AddCommGroup X] [Algebra K S] {d s : ℕ}
    (P : Coordinates R S K X d s)

def Realizes (B : Type*) [AddCommGroup B] : Prop :=
  ∃ e : S ≃ₐ[K] MvPolynomial (Fin (d + 1)) K,
    ∀ x, ∃ M : Projective.Model (P.data x) (AlgebraicClosure K) B,
      ∀ v r, MvPolynomial.aeval v (e r) = M.evAux v r

variable {B : Type*} [AddCommGroup B] (realizes : P.Realizes B)
    (fibres : ∀ m : ℕ, 2 ≤ m → ∀ y : B, {z : B | m • z = y}.Finite)

include realizes fibres in
theorem finite (x : X) (m : ℕ) (hm : 2 ≤ m) (i : Fin d)
    (b : R × (Fin d → R)) (hb : b ∈ Projective.branches (P.data x) m) :
    Module.Finite K (S ⧸ Ideal.span (Set.range (Projective.system (P.data x) i b))) := by
  obtain ⟨e, he⟩ := realizes
  obtain ⟨M, eM⟩ := he x
  apply Chart.finite_quotient_of_model e
  refine (Projective.finite_system M m i b hb (fibres m hm M.target)).subset ?_
  intro v hv j
  rw [← eM]
  exact hv j

def input (x : X) : Atlas.Input R S K X d s where
  D := P.data x
  M := P.rational x
  finite := finite P realizes fibres x
  coord := P.coord
  ev := P.ev
  on_coord := P.on_coord
  agree := P.agree x
  read := P.read
  read_spec := P.read_spec x

def tests [Encodable S] [DecidableEq S] [DecidableEq K] [DecidableEq X]
    (codes : Chart.Codes K S) (roots : Polynomial K → List K)
    (correct : ∀ p : Polynomial K, p ≠ 0 → ∀ a : K, a ∈ roots p ↔ p.eval a = 0) :
    FibreTests X :=
  Atlas.fibreTests codes roots correct (input P realizes fibres) P.target

end Coordinates
end Q472.Abelian
