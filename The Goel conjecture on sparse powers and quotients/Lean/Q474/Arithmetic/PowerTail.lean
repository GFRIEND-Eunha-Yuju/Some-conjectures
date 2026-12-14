import Q474.Arithmetic.PisotClasses

/-! Searching simultaneously for an identity and a failing term
decides each progression without knowing any height bound. -/
namespace Q474.Arithmetic.StackField
open Q474.Decision Q474.Decision.FieldCode OAI.NumberTheory.Transcendence.Effective

abbrev PisotInput := List Rational.Code × ℕ × List (List Code × Code)

structure PowerInstance (input : PisotInput) where
  K : Type
  [field : Field K]
  [nf : NumberField K]
  a : K
  F : List (List K × K)
  hgen : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤
  ha : IsIntegral ℤ a
  hr : Rational.Relation a input.1
  hf : SeriesRepresents a input.2.2 F
  hd : 0 < input.2.1
  hne : ∀ t ∈ F, t.2 ≠ 0
  hsimple : ∀ t ∈ F, t.1.length ≤ 1

attribute [instance] PowerInstance.field PowerInstance.nf

def pisotProbe (u : PisotInput × ℕ) : Bool :=
  rawDetect u.1.1 u.1.2.1 (evalSum u.1.2.2 u.2)

theorem effective_pisotProbe : Eff pisotProbe := by
  apply eff_iff_computable.mpr
  have hr : Primrec (fun u : PisotInput × ℕ => u.1.1) := Primrec.fst.comp Primrec.fst
  have hd : Primrec (fun u : PisotInput × ℕ => u.1.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hf : Primrec (fun u : PisotInput × ℕ => u.1.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  exact (rawDetect_primrec.comp (hr.pair hd) (evalSum_primrec.comp hf Primrec.snd)).to_comp

variable {input : PisotInput} (p : PowerInstance input)

theorem PowerInstance.probe (n : ℕ) :
    pisotProbe (input,n) = true ↔ ∃ y : p.K, y ^ input.2.1 = seriesValue p.F n :=
  rawDetect_correct p.hgen p.ha p.hr p.hd _ _ (evalSum_represents p.hf n)

def PowerRow (r : ℕ) (v : Option (List (List Code × Code))) : Prop :=
  (v = none ∧ ∃ M : ℕ, ∀ m, (∃ y : p.K, y ^ input.2.1 =
    seriesValue p.F (autoStep input.1 input.2.1 * m + r)) → m < M) ∨
  ∃ cs s, v = some cs ∧ SeriesRepresents p.a cs (toSeries (simpleTerms s)) ∧
    RootWitness p.F (autoStep input.1 input.2.1) r input.2.1 s

theorem PowerInstance.search (r : ℕ) (hr : r < autoStep input.1 input.2.1) :
    ∃ u : ℕ × List (p.K × p.K),
      RootWitness p.F (autoStep input.1 input.2.1) r input.2.1 u.2 ∨
      pisotProbe (input,autoStep input.1 input.2.1 * u.1 + r) ≠ true := by
  obtain ⟨M,hM⟩ := pisot_classes p.hgen p.ha p.hr p.hd p.hf p.hne p.hsimple
  rcases hM r hr with h | h
  · obtain ⟨s,hs⟩ := rootWitness_exists _ _ _ _ h
    exact ⟨(0,s),Or.inl hs⟩
  · exact ⟨(M,[]),Or.inr fun he => (Nat.lt_irrefl M) (h M ((p.probe _).mp he))⟩

theorem PowerInstance.finite (r : ℕ) (hr : r < autoStep input.1 input.2.1)
    (m : ℕ) (hm : pisotProbe (input,autoStep input.1 input.2.1 * m + r) ≠ true) :
    PowerRow p r none := by
  obtain ⟨M,hM⟩ := pisot_classes p.hgen p.ha p.hr p.hd p.hf p.hne p.hsimple
  rcases hM r hr with ⟨b,_,hb⟩ | h
  · exact (hm ((p.probe _).mpr ⟨b m,hb m⟩)).elim
  · exact Or.inl ⟨rfl,M,h⟩

end Q474.Arithmetic.StackField
