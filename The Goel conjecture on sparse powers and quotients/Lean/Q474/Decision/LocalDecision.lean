import Q474.Decision.LocalSearch
import Q474.Decision.TraceLattice
import Q474.Decision.DualCodes

namespace Q474.Decision.FieldCode

open NumberField

def localResult (u : LocalInput) (r : LocalRows) : Bool :=
  boxSearch u.1 r.2.2 (dualCodes u.1) 1 1 (latticeBudget u.1 r.2.2)

theorem localResult_primrec : Primrec₂ localResult := by
  have hr : Primrec (fun z : LocalInput × LocalRows => z.1.1) := Primrec.fst.comp Primrec.fst
  have hq : Primrec (fun z : LocalInput × LocalRows => z.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have h := boxSearch_comp hr hq (dualCodes_primrec.comp hr) (Primrec.const 1)
    (Primrec.const 1) (latticeBudget_primrec.comp hr hq)
  exact Primrec₂.mk (h.of_eq fun _ => rfl)

noncomputable def localDecision (u : LocalInput) : Part Bool :=
  (localRows u).map (localResult u)

theorem localDecision_partrec : Partrec localDecision :=
  localRows_partrec.map localResult_primrec.to_comp

variable {K : Type*} [Field K] [NumberField K] {a x : K} {z : 𝓞 K} {u : LocalInput}

theorem localResult_correct (hgen : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤)
    (ha : IsIntegral ℤ a) (hr : Rational.Relation a u.1)
    (hz : Represents a u.2.1 (z : K)) (hx : Represents a u.2.2 x)
    {r : LocalRows} (h : localOK u r = true) :
    localResult u r = true ↔ x ∈ (placeSupport z).integer K := by
  simp only [localOK, Bool.and_eq_true] at h
  have hdual := dualCodes_correct hr hgen
  have hd := Rational.coverOK_integral hr ha hdual h.1.2
  have he := (Rational.rowOK_iff hr (raised_correct hgen hr hz hx r) _).mp h.2
  have hi : IsIntegral ℤ ((Rational.commonDen r.1 : K) * x) := by
    rw [(Rational.rowOK_iff hr hx _).mp h.1.1]
    exact Rational.eval_integral ha _
  exact (lattice_iff hgen ha hr hdual (Rational.bundleDen_pos _) hd he).trans
    (mem_integer_iff_mul_pow z (Rational.commonDen_pos _) hi).symm

theorem localDecision_correct (hgen : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤)
    (ha : IsIntegral ℤ a) (hr : Rational.Relation a u.1)
    (hz : Represents a u.2.1 (z : K)) (hx : Represents a u.2.2 x) :
    ∃ b, localDecision u = Part.some b ∧ (b = true ↔ x ∈ (placeSupport z).integer K) := by
  obtain ⟨r, hr', h⟩ := localRows_correct hgen hr hz hx
  exact ⟨localResult u r, by rw [localDecision, hr', Part.map_some],
    localResult_correct hgen ha hr hz hx h⟩

end Q474.Decision.FieldCode
