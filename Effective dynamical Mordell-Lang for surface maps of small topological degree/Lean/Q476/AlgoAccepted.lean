import Q476.AlgoProposal
import Q476.AlgoVectorBounds
import Q476.GrowthFieldInterface
import Q476.AlgoArithmetic

/-! A proposed step, two families of polynomial vectors, and exceptional
equations can all be checked before the orbit search starts. -/

namespace Q476.Algo

open Growth VectorCert

structure Instance (K : Type*) [Field K] [NumberField K] (d : ℕ) where
  table : RationalTable K
  P : NormalPoint K d
  charts : List (Fin d → PolyExpr (Fin d) K)
  homogeneous : ∀ chart ∈ charts, ∃ n : ℕ, ∀ j, (chart j).toMv.IsHomogeneous n
  target : List (PolyExpr (Fin d) K)
  surface : DNF (Fin d) K

namespace Instance

variable {K : Type*} [Field K] [NumberField K] [DecidableEq K] [Encodable K]
  {d : ℕ} (a : Instance K d)

def homogeneousTest (p : PolyExpr (Fin d) K) : Bool :=
  let s := p.support
  let n := s.sup fun m => ∑ i, m i
  decide (∀ m ∈ s, (∑ i, m i) = n)

theorem homogeneousTest_iff (p : PolyExpr (Fin d) K) :
    homogeneousTest p = true ↔ ∃ n : ℕ, p.toMv.IsHomogeneous n := by
  simp only [homogeneousTest, decide_eq_true_eq, PolyExpr.support_eq]
  have weight (m : Fin d →₀ ℕ) :
      Finsupp.weight (1 : Fin d → ℕ) m = ∑ i, m i := by
    change Finsupp.weight (fun _ : Fin d => (1 : ℕ)) m = _
    rw [← Finsupp.degree_eq_weight_one, Finsupp.degree_eq_sum]
  constructor
  · intro h
    refine ⟨p.toMv.support.sup (fun m => ∑ i, m i), ?_⟩
    intro m hm
    rw [weight]
    exact h m (MvPolynomial.mem_support_iff.mpr hm)
  · rintro ⟨n, h⟩ m hm
    apply le_antisymm (Finset.le_sup (f := fun t : Fin d →₀ ℕ => ∑ i, t i) hm)
    apply Finset.sup_le
    intro t ht
    rw [← weight, ← weight, h (MvPolynomial.mem_support_iff.mp ht),
      h (MvPolynomial.mem_support_iff.mp hm)]

def accept (p : Proposal K d) : Bool :=
  decide (0 < p.step ∧ 1 ≤ p.b ∧ 0 < p.triplePower ∧ 0 < p.pairPower) &&
  VectorCert.test a.table p.triples ![p.b, 1] p.triplePower &&
  VectorCert.test a.table p.pairs ![p.b^(p.degree+1)*p.degree+1] p.pairPower &&
  Proposal.geometricTests a.charts a.surface a.target p &&
  p.projected.all (fun f => f.all homogeneousTest)

theorem accept_iff (p : Proposal K d) :
    a.accept p = true ↔ 0 < p.step ∧ 1 ≤ p.b ∧ 0 < p.triplePower ∧ 0 < p.pairPower ∧
    VectorCert.test a.table p.triples ![p.b, 1] p.triplePower = true ∧
    VectorCert.test a.table p.pairs ![p.b^(p.degree+1)*p.degree+1] p.pairPower = true ∧
    Proposal.geometricTests a.charts a.surface a.target p = true ∧
    ∀ f ∈ p.projected, ∀ q ∈ f, ∃ n : ℕ, q.toMv.IsHomogeneous n := by
  simp only [accept, Bool.and_eq_true, decide_eq_true_eq, and_assoc, List.all_eq_true,
    homogeneousTest_iff]

def accepted (p : Proposal K d) (hp : a.accept p = true) : FieldProjective K d where
  codes := a.table.fieldData
  P := a.P
  charts := a.charts
  homogeneous := a.homogeneous
  target := a.target
  projected := p.projected
  b := p.b
  degree := p.degree
  tripleCoeff := VectorCert.fieldBound a.table.fieldData p.triples
  pairCoeff := VectorCert.fieldBound a.table.fieldData p.pairs
  hb := ((a.accept_iff p).mp hp).2.1
  triplePos := VectorCert.fieldBound_pos a.table.fieldData p.triples
  pairPos := VectorCert.fieldBound_pos a.table.fieldData p.pairs

def select (possible : ∃ p, a.accept p = true) :
    {p : Proposal K d // a.accept p = true} :=
  Proposal.search a.accept possible

variable {L : Type*} [Field L] [DecidableEq L] [CharZero L] [Encodable L] [IsAlgClosed L]
  {s : ℕ} [TopologicalSpace (NormalPoint L d)] [T1Space (NormalPoint L d)]
  {φ : K →+* L} {components : Fin s → DNF (Fin d) L}

theorem accepted_certificates (p : Proposal K d) (hp : a.accept p = true)
    (g : ComponentLoci φ a.charts p.step components)
    (start : mapNormal φ a.P ∈ g.surface)
    (stable : ∀ x y, mapNormal φ x ∈ g.surface →
      projectiveStep a.charts x = some y → mapNormal φ y ∈ g.surface)
    (onSurface : ∀ x, mapNormal φ x ∈ g.surface → DNF.Holds a.surface x.val)
    (cover : ∀ x, mapNormal φ x ∈ g.surface →
      DNF.Holds (exceptionFormula a.target p.projected) x.val →
      ∃ c, DNF.Holds (components c) (mapNormal φ x).val) :
    (a.accepted p hp).input.Certificates p.step g := by
  obtain ⟨_, _, hm, hl, tv, pv, tests, _⟩ := (a.accept_iff p).mp hp
  obtain ⟨_, triple, pair⟩ :=
    (Proposal.geometricTests_iff a.charts a.surface a.target p).mp tests
  refine ⟨start, stable, ?_, ⟨p.triplePower, hm, ?_⟩, ⟨p.pairPower, hl, ?_⟩⟩
  · intro x hx he
    exact cover x hx ((exceptionFormula_iff a.target p.projected x).mpr he)
  · intro x y z hx xy yz outside
    exact witness_of_works (fieldTest_valid a.table.fieldData a.table p.triples _ _ tv)
      (tripleTest_sound a.charts a.surface _ p.step p.b p.triplePower p.triples
        triple x y z (onSurface x hx) xy yz
        (fun h => outside ((exceptionFormula_iff a.target p.projected x).mp h)))
  · intro x y hx run inside
    exact witness_of_works (fieldTest_valid a.table.fieldData a.table p.pairs _ _ pv)
      (pairTest_sound a.charts a.surface _ _ p.pairPower p.pairs pair
        x y (onSurface x hx) run ((exceptionFormula_iff a.target p.projected y).mpr inside))

end Instance
end Q476.Algo
