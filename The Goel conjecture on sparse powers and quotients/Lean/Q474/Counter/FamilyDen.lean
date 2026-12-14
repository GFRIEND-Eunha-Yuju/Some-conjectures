import Q474.Counter.CodedHeight
import Q474.Counter.BoundaryPrimes

/-! Clear a list of elements and their inverses simultaneously. The test
at a finite place uses a single rational integer, even after base change. -/

open OAI.NumberTheory.Transcendence.Arith Q474.Decision Q474.Decision.FieldCode
open scoped NumberField Classical

namespace Q474.Counter

def unitCodes (ps : List FieldCode.Code) := ps ++ ps.map (binary 5 [1])

theorem unitCodes_primrec : Primrec unitCodes := by
  have h : Primrec₂ (fun (_ : List FieldCode.Code) (p : FieldCode.Code) =>
      binary 5 [1] p) := Primrec₂.mk ((binary_primrec 5).comp (Primrec.const [1]) Primrec.snd)
  exact Primrec.list_append.comp Primrec.id (Primrec.list_map Primrec.id h)

noncomputable def familyDen (z : List Rational.Code × List FieldCode.Code) : Part ℕ :=
  (familyData (z.1, unitCodes z.2)).map Prod.fst

theorem familyDen_partrec : Partrec familyDen :=
  (familyData_partrec.comp (Primrec.fst.pair (unitCodes_primrec.comp Primrec.snd)).to_comp).map
    (Computable₂.mk (Computable.fst.comp Computable.snd))

variable {K L α : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Fintype α]
    {a : K} {rel : List Rational.Code} {ps : List FieldCode.Code} {xs : List K}

theorem unitCodes_correct (hx : List.Forall₂ (Represents a) ps xs) :
    List.Forall₂ (Represents a) (unitCodes ps) (xs ++ xs.map (·⁻¹)) := by
  refine List.rel_append hx ?_
  induction hx with
  | nil => exact .nil
  | cons h _ ih => exact .cons (by simpa only [one_div] using (one a).div h) ih

theorem familyDen_correct (hgen : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤)
    (ha : IsIntegral ℤ a) (hr : Rational.Relation a rel)
    (hx : List.Forall₂ (Represents a) ps xs) (e : K →+* L) :
    ∃ D, familyDen (rel, ps) = Part.some D ∧ 0 < D ∧
      ∀ v : FinPlace L, v.valuation L (D : L) = 1 →
        ∀ x ∈ xs, v.abv (e x) ≤ 1 ∧ (x ≠ 0 → v.abv (e x) = 1) := by
  obtain ⟨dy,he,hD,_,hi,_⟩ := familyData_correct hgen ha hr (unitCodes_correct hx)
  refine ⟨dy.1, by simp only [familyDen,he,Part.map_some],hD,?_⟩
  have hint (x : K) (hx : x ∈ xs ++ xs.map (·⁻¹)) :
      IsIntegral ℤ ((dy.1 : L) * e x) := by
    have hf : (algebraMap ℤ L).comp (RingHom.id ℤ) = e.comp (algebraMap ℤ K) := by
      ext
      simp
    simpa only [map_mul, map_natCast] using
      IsIntegral.map_of_comp_eq (RingHom.id ℤ) e hf (hi x hx)
  intro v hv x hmem
  have hi' := hint x (List.mem_append_left _ hmem)
  refine ⟨?_, fun hn => unit_of_denominator ((map_ne_zero_iff _ e.injective).mpr hn)
    dy.1 hi' ?_ v hv⟩
  · have h := (FinPlace.isIntegral_iff _).mp hi' v
    rwa [map_mul, abv_eq_one_of_valuation v hv, one_mul] at h
  · simpa only [map_inv₀] using
      hint x⁻¹ (List.mem_append_right _ (List.mem_map.mpr ⟨x,hmem,rfl⟩))

theorem graph_units {n : ℕ} (e : K →+* L) (g : α → K) (hg : ∀ j, g j ≠ 0)
    (hmem : ∀ j, g j ∈ xs) (S : Fin n → Finset (Option α → ℤ))
    (c : Fin n → (Option α → ℤ) → K) (hc : ∀ i, ∀ u : ↥(S i), c i u.val ∈ xs)
    (v : FinPlace L) (h : ∀ x ∈ xs, v.abv (e x) ≤ 1 ∧ (x ≠ 0 → v.abv (e x) = 1)) :
    (∀ r, ∀ u : ↥(S r), v.abv (e (c r u.val)) ≤ 1) ∧
      (∀ r, ∀ u : ↥(S r), v.abv (e (∏ j, g j ^ u.val (some j))) = 1) := by
  refine ⟨fun r u => (h _ (hc r u)).1,?_⟩
  intro r u
  have hu (j : α) : v.abv (e (g j)) = 1 := (h _ (hmem j)).2 (hg j)
  simp only [map_prod, map_zpow₀, hu, one_zpow, Finset.prod_const_one]

end Q474.Counter
