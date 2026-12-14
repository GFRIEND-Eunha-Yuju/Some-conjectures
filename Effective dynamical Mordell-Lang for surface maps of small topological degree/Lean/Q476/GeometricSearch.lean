import Q476.UnivariateCode
import Q476.RabinCandidate
import Q476.ZeroSearch

/-! Geometric feasibility for equations over the input field.
    Neither search enumerates the elements of the algebraic closure. -/
namespace Q476.Algo.GeometricSearch
open UnivariateCode
variable {K : Type*} [Field K] [DecidableEq K] [CharZero K] [Encodable K] {n : ℕ}

abbrev Words (K : Type*) := List (UnitIdeal.Code 1 K)
abbrev Proposal (K : Type*) := UnitIdeal.Code 1 K × Words K × Words K

def read (g : Words K) (i : Fin n) : U K :=
  UnitIdeal.expression (g[i.val]?.getD [])

theorem read_onto (f : Fin n → Polynomial K) :
    ∃ g : Words K, (fun i : Fin n => poly (read g i)) = f := by
  choose a ha using fun i => UnivariateCode.onto (f i)
  refine ⟨List.ofFn a, ?_⟩
  funext i
  simp [read, i.isLt, ha]

theorem mul_poly (p q : U K) : poly (.mul p q) = poly p * poly q := by
  simp [poly, PolyExpr.toMv]

variable (F : List (PolyExpr (Fin n) K))

noncomputable def eqs (i : Fin F.length) := (F.get i).toMv

def Geometric : Prop :=
  ∃ x : Fin n → AlgebraicClosure K, ∀ i, MvPolynomial.aeval x (eqs F i) = 0

def valid (a : Proposal K) : Bool :=
  let p := UnitIdeal.expression a.1
  nonconstant p && decide (∀ i : Fin F.length,
    equal (plug (read a.2.1) (F.get i)) (.mul p (read a.2.2 i)) = true)

theorem valid_iff (a : Proposal K) :
    valid F a = true ↔
      1 ≤ (poly (UnitIdeal.expression a.1)).natDegree ∧
      ∀ i : Fin F.length, MvPolynomial.aeval (fun j : Fin n => poly (read a.2.1 j))
        (eqs F i) = poly (UnitIdeal.expression a.1) * poly (read a.2.2 i) := by
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq, nonconstant_iff,
    equal_iff, plug_poly, mul_poly, eqs]

theorem sound (a : Proposal K) (h : valid F a = true) : Geometric F := by
  obtain ⟨hd,hs⟩ := (valid_iff F a).mp h
  let p := poly (UnitIdeal.expression a.1)
  have hn : p.degree ≠ 0 := by
    intro he
    have hh : p.natDegree = 0 := by rw [Polynomial.natDegree, he]; rfl
    change 1 ≤ p.natDegree at hd
    omega
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_aeval_eq_zero (AlgebraicClosure K) p hn
  let g := fun j : Fin n => poly (read a.2.1 j)
  refine ⟨fun j => Polynomial.aeval z (g j), ?_⟩
  intro i
  rw [← MvPolynomial.comp_aeval_apply g (Polynomial.aeval z) (eqs F i)]
  have hs' : MvPolynomial.aeval g (eqs F i) = p * poly (read a.2.2 i) := hs i
  rw [hs', map_mul, hz, zero_mul]

theorem complete (h : Geometric F) : ∃ a, valid F a = true := by
  obtain ⟨p,g,_,hd,hg⟩ := Semicontinuity.candidate_of_common_zero (eqs F) h
  choose q hq using fun i => show ∃ r, MvPolynomial.aeval g (eqs F i) = p * r from hg i
  obtain ⟨b,hb⟩ := UnivariateCode.onto p
  obtain ⟨l,hl⟩ := read_onto g
  obtain ⟨r,hr⟩ := read_onto q
  refine ⟨(b,l,r), (valid_iff F _).mpr ?_⟩
  dsimp only
  rw [hb, hl]
  exact ⟨hd, fun i => by rw [show poly (read r i) = q i from congrFun hr i]; exact hq i⟩

def test (c : ℕ) : Bool :=
  valid F ((Encodable.decode (α := Proposal K) c).getD ([], [], []))

theorem test_iff : (∃ c, test F c = true) ↔ Geometric F := by
  constructor
  · rintro ⟨c,h⟩
    exact sound F _ h
  · intro h
    obtain ⟨a,ha⟩ := complete F h
    exact ⟨Encodable.encode a, by simpa [test, Encodable.encodek] using ha⟩

theorem excluded_iff : (∃ c, ZeroSearch.excluded F c = true) ↔ ¬Geometric F := by
  unfold Geometric
  rw [← Semicontinuity.exists_certificate_iff_no_common_zero (eqs F)]
  simp only [ZeroSearch.excluded, PolyExpr.identicalZero_iff, UnitIdeal.combination_eq]
  constructor
  · rintro ⟨c,h⟩
    exact ⟨fun i => (UnitIdeal.expression
      (((Encodable.decode (α := List (UnitIdeal.Code n K)) c).getD [])[i.val]?.getD [])).toMv, h⟩
  · rintro ⟨q,hq⟩
    choose b hb using fun i => UnitIdeal.onto (q i)
    refine ⟨Encodable.encode (List.ofFn b), Eq.trans (Finset.sum_congr rfl ?_) hq⟩
    intro i _
    simp [Encodable.encodek, i.isLt, hb, eqs]

theorem halts : ∃ c, (test F c || ZeroSearch.excluded F c) = true := by
  by_cases h : Geometric F
  · obtain ⟨c,hc⟩ := (test_iff F).mpr h
    exact ⟨c, by simp [hc]⟩
  · obtain ⟨c,hc⟩ := (excluded_iff F).mpr h
    exact ⟨c, by simp [hc]⟩

def solve : Bool := test F (Nat.find (halts F))

theorem solve_iff : solve F = true ↔ Geometric F := by
  constructor
  · intro h
    exact (test_iff F).mp ⟨_, h⟩
  · intro h
    suffices ∀ c, (test F c || ZeroSearch.excluded F c) = true → test F c = true from
      this _ (Nat.find_spec (halts F))
    intro c hc
    have hn : ZeroSearch.excluded F c ≠ true := fun hb => (excluded_iff F).mp ⟨c,hb⟩ h
    simpa [Bool.eq_false_iff.mpr hn] using hc

end Q476.Algo.GeometricSearch

