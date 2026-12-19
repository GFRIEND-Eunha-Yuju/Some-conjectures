import PositiveOutsideProgram
import PositiveProjectedValid
import PositiveProjectedGraph
import PositiveExcluded
import PositiveProjectedAtlas
open AlgebraicGeometry CategoryTheory NumberField Bridge434.Cech ZeroJoin
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open OAI.NumberTheory.Transcendence.Arith Q478.External
namespace Positive
noncomputable section
set_option maxHeartbeats 8500000
set_option synthInstance.maxSize 3000
set_option synthInstance.maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
variable {K : IntermediateField ℚ ℂ} [NumberField K] {s : List (𝓞 K)}
  {D : Atlas (placeOpen K s).toScheme} [GroupoidLaws D]
  {U A B : Type} [CommRing U] [CommRing A] [CommRing B] [Algebra U A]
  {d w k : ℕ} (T : Chart D U A B d w k)
  (b : Spec (CommRingCat.of K) ⟶ (placeOpen K s).toScheme)

open OAI.NumberTheory.Transcendence.Arith.Local OAI.NumberTheory.EffectiveVojta
variable {R : Type} [CommRing R] {r n m l : ℕ}
  {E : IntermediateField ℚ ℂ} [NumberField E]

def Excludes (g : Coeff × EqProjective →. Poly) : Prop :=
  ∀ (M : IntermediateField ℚ ℂ) [NumberField M] (α : M)
    (c : Coeff) (q : EqProjective) (r : ℕ), AdmissibleTarget M α c q r →
    ∃ p ∈ g (c,q), ∀ y : Fin r → qbar,
      Outside (IntermediateField.inclusion (nf_le_qbar M) α) q p y →
      ¬ ∀ i, (y i : ℂ) ∈ M

theorem exists_excludes : ∃ g, Partrec g ∧ Excludes g := outside_program

theorem apply_outside {N : ℕ} (f : R →+* qbar) (hf : ∀ c, (f c : ℂ) ∈ E)
    (hint : ∀ p : Nat.Primes, N < p.val → ∀ ι : qbar →+* Qpbar p, ∀ c, ‖ι (f c)‖ ≤ 1)
    (P : Projected R (Fin k ⊕ Fin r))
    (H : Fin m → Projected R (Fin k ⊕ Fin r ⊕ Fin n ⊕ Fin n))
    (C : Fin m → Bool → Fin n → Fin l → Fin l → MvPolynomial (Fin k ⊕ Fin m) R)
    (diag : ∀ x i y u v, atlasWitness T (H i) f x y u v → ∑ j, u j * v j = 1)
    (orth : ∀ x i y u v y' u' v', atlasWitness T (H i) f x y u v →
      atlasWitness T (H i) f x y' u' v' → y ≠ y' → ∑ j, u j * v' j = 0)
    (cover : ∀ x, ∃ Y : Fin m → qbar, Y ≠ 0 ∧ ∀ i, Y i ≠ 0 → ∀ y ∈ atlasValues T P f x,
      ∃ u v, atlasWitness T (H i) f x y u v ∧ ∃ L : Fin l → qbar, L ≠ 0 ∧
        ∀ (s : Bool) j a, (if s then u j else v j) * L a =
          ∑ b, (C i s j a b).eval₂ f (Sum.elim (coordinates T x)
            (fun z => Y z / Y i)) * L b)
    (h : K ≤ E) (hb : b ≫ (placeOpen K s).ι = Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) K)))
    (hd : (NumberField.discr E).natAbs ≤ N)
    (hs : ∀ p : Nat.Primes, N < p.val → ∀ ι : qbar →+* Qpbar p,
      ¬ ∀ u ∈ s, u ∈ (finPlace K ι).asIdeal)
    (g : Coeff × EqProjective →. Poly) (hg : Excludes g)
    (α : commonField N (n * Module.finrank ℚ E)) (c : Coeff) (q : EqProjective)
    (ht : AdmissibleTarget (commonField N (n * Module.finrank ℚ E)) α c q r)
    (p : Poly) (hp : p ∈ g (c,q))
    {u v : Eqns k} (hu : Valid T b u) (sub : points v ⊆ points u)
    (cut : ∀ y, coordinates T y ∈ points u → coordinates T y ∉ points v →
      ∃ z, Outside (IntermediateField.inclusion (nf_le_qbar (commonField N (n * Module.finrank ℚ E))) α) q p z ∧
        ∀ x, OrbitChart.Rel (D := D) x y → z ∈ atlasValues T P f x) :
    Valid T b v := by
  obtain ⟨p',hp',lang⟩ := hg _ α c q r ht
  have eq := Part.mem_unique hp' hp
  subst p'
  exact projected_valid T b f hf hint P H C diag orth cover h hb hd hs _ lang hu sub cut

#print axioms exists_excludes
#print axioms apply_outside
end
end Positive
