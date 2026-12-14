import Q472.FieldModel.Characteristic
import Q472.FieldModel.Irred
import Q472.FieldModel.Primitive
import Q472.FieldModel.Roots

/-!
# Uniform search for a common splitting field

The code contains the coefficients below the leading one of a monic
integer polynomial, and two lists of roots and quotient witnesses.
All runtime calculations take place on lists of integers or rationals.
The ordinary quotient field appears only in the proof of soundness.
-/

namespace Q472.FieldModel.Find

open Q472.Spectrum.FieldData

local instance charZero (P : Polynomial ℚ) [Fact (Irreducible P)] :
    CharZero (AdjoinRoot P) :=
  charZero_of_injective_algebraMap (algebraMap ℚ (AdjoinRoot P)).injective

abbrev Witness := List (List ℚ) × List (List ℚ)
abbrev Candidate := List ℤ × Witness × Witness

def modulus (p : List ℤ) : List ℚ := (p ++ [1]).map (fun i : ℤ => (i : ℚ))

theorem modulus_eq (p : List ℤ) :
    Lists.poly (modulus p) = (Lists.poly (p ++ [1])).map (Int.castRingHom ℚ) :=
  Monic.map_cast _

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

def characteristic (A : Matrix ι ι ℤ) : List ℚ :=
  (Characteristic.characteristic A).map (fun i : ℤ => (i : ℚ))

theorem characteristic_eq (A : Matrix ι ι ℤ) :
    Lists.poly (characteristic A) = A.charpoly.map (Int.castRingHom ℚ) := by
  rw [characteristic, Monic.map_cast, Characteristic.characteristic_spec]

def test (A : Matrix ι ι ℤ) (p : List ℤ) (u : Witness) : Bool :=
  Roots.check (characteristic A) (modulus p) u.1 u.2

def check (A B : Matrix ι ι ℤ) (c : Candidate) : Bool :=
  Irred.check c.1 && (test A c.1 c.2.1 && test B c.1 c.2.2)

def SplitsOver (P : Polynomial ℚ) (A B : Matrix ι ι ℤ) : Prop :=
  ∃ hi : Irreducible P,
    letI : Fact (Irreducible P) := ⟨hi⟩
    (operator (K := AdjoinRoot P) A).charpoly.Splits ∧
      (operator (K := AdjoinRoot P) B).charpoly.Splits

theorem test_iff (A : Matrix ι ι ℤ) (p : List ℤ)
    [Fact (Irreducible (Lists.poly (modulus p)))] :
    (operator (K := AdjoinRoot (Lists.poly (modulus p))) A).charpoly.Splits ↔
      ∃ u : Witness, test A p u = true := by
  have hf : (Lists.poly (characteristic A)).Monic := by
    rw [characteristic_eq]
    exact A.charpoly_monic.map _
  have he : (Lists.poly (characteristic A)).map
      (algebraMap ℚ (AdjoinRoot (Lists.poly (modulus p)))) =
      (operator (K := AdjoinRoot (Lists.poly (modulus p))) A).charpoly := by
    rw [characteristic_eq, Polynomial.map_map, operator_charpoly]
    exact congrArg (fun f => A.charpoly.map f) (Subsingleton.elim _ _)
  rw [← he, Roots.splits_iff (characteristic A) (modulus p) hf]
  constructor
  · rintro ⟨r, q, h⟩
    exact ⟨(r, q), h⟩
  · rintro ⟨⟨r, q⟩, h⟩
    exact ⟨r, q, h⟩

theorem check_sound (A B : Matrix ι ι ℤ) (c : Candidate)
    (hc : check A B c = true) :
    0 < c.1.length ∧ SplitsOver (Lists.poly (modulus c.1)) A B := by
  rw [check, Bool.and_eq_true, Bool.and_eq_true, Irred.check_iff] at hc
  have hi : Irreducible (Lists.poly (modulus c.1)) := by
    rw [modulus_eq]
    exact hc.1.2
  letI : Fact (Irreducible (Lists.poly (modulus c.1))) := ⟨hi⟩
  exact ⟨hc.1.1, hi, (test_iff A c.1).mpr ⟨_, hc.2.1⟩,
    (test_iff B c.1).mpr ⟨_, hc.2.2⟩⟩

theorem exists_candidate (A B : Matrix ι ι ℤ) :
    ∃ c : Candidate, check A B c = true := by
  obtain ⟨P, hp, hpos, hi, hsplit⟩ := Primitive.exists_model A B
  obtain ⟨p, he⟩ := Monic.exists_list P hp
  have hdeg : 0 < p.length := by
    rw [← Monic.degree p, he]
    exact hpos
  have hs : SplitsOver (Lists.poly (modulus p)) A B := by
    rw [modulus_eq, he]
    exact ⟨hi, hsplit⟩
  obtain ⟨hirr, hAB⟩ := hs
  letI : Fact (Irreducible (Lists.poly (modulus p))) := ⟨hirr⟩
  obtain ⟨u, hu⟩ := (test_iff A p).mp hAB.1
  obtain ⟨v, hv⟩ := (test_iff B p).mp hAB.2
  have hok : Irred.check p = true := by
    rw [Irred.check_iff, he]
    exact ⟨hdeg, hi⟩
  exact ⟨(p, u, v), by simp only [check, hok, hu, hv, Bool.true_and]⟩

def decode (n : ℕ) : Candidate :=
  (Encodable.decode n : Option Candidate).getD ([], ([], []), ([], []))

theorem exists_index (A B : Matrix ι ι ℤ) :
    ∃ n : ℕ, check A B (decode n) = true := by
  obtain ⟨c, hc⟩ := exists_candidate A B
  refine ⟨Encodable.encode c, ?_⟩
  rw [decode, Encodable.encodek]
  exact hc

def search (A B : Matrix ι ι ℤ) : Candidate :=
  decode (Nat.find (exists_index A B))

theorem search_ok (A B : Matrix ι ι ℤ) : check A B (search A B) = true :=
  Nat.find_spec (exists_index A B)

theorem search_spec (A B : Matrix ι ι ℤ) :
    0 < (search A B).1.length ∧
      SplitsOver (Lists.poly (modulus (search A B).1)) A B :=
  check_sound _ _ _ (search_ok A B)

end Q472.FieldModel.Find
