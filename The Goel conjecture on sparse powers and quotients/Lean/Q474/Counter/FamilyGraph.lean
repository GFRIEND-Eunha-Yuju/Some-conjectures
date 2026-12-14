import Q474.Counter.FamilyWidth
import Q474.Decision.GraphIsolation

/-! First compute the denominator of the graph error coefficient. Once
the graph estimate supplies P and C, compute the isolation threshold. -/

open OAI.NumberTheory.Vojta OAI.NumberTheory.Transcendence.Arith
open Q474.Decision Q474.Decision.FieldCode
open scoped Classical NumberField

namespace Q474.Counter

abbrev GraphFamily := List Rational.Code × List FieldCode.Code

noncomputable def familyGraphRate (z : GraphFamily × ℕ) : Part ℕ :=
  (familyHeights z.1).map fun gr => errorDen (fieldScale z.1.1) z.2 gr.1

theorem familyGraphRate_partrec : Partrec familyGraphRate := by
  have h : Primrec (fun z : (GraphFamily × ℕ) × ℕ × ℕ =>
      errorDen (fieldScale z.1.1.1) z.1.2 z.2.1) :=
    errorDen_primrec.comp ((fieldScale_primrec.comp
      (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))).pair
        ((Primrec.snd.comp Primrec.fst).pair (Primrec.fst.comp Primrec.snd)))
  exact (familyHeights_partrec.comp Computable.fst).map (Computable₂.mk h.to_comp)

abbrev GraphRequest := (GraphFamily × ℕ) × ℕ × ℕ × ℕ

noncomputable def familyGraphCut (z : GraphRequest) : Part ℕ :=
  (familyHeights z.1.1).bind fun gr =>
    (familyWidth z.1).map fun W => graphCut (fieldScale z.1.1.1) z.2.1 z.2.2.1 W z.2.2.2 gr.2

set_option maxHeartbeats 800000 in
private theorem graphCut_map : Computable₂ (fun (z : GraphRequest × ℕ × ℕ) (W : ℕ) =>
    graphCut (fieldScale z.1.1.1.1) z.1.2.1 z.1.2.2.1 W z.1.2.2.2 z.2.2) := by
  have h : Primrec (fun z : (GraphRequest × ℕ × ℕ) × ℕ => z.1.1) := Primrec.fst.comp Primrec.fst
  have hl := Primrec.fst.comp (Primrec.snd.comp h)
  have ht := Primrec.snd.comp (Primrec.snd.comp h)
  have hs := fieldScale_primrec.comp (Primrec.fst.comp
    (Primrec.fst.comp (Primrec.fst.comp h)))
  have hr : Primrec (fun z : (GraphRequest × ℕ × ℕ) × ℕ => z.1.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have hm := graphCut_primrec.comp (hs.pair (hl.pair ((Primrec.fst.comp ht).pair
    (Primrec.snd.pair ((Primrec.snd.comp ht).pair hr)))))
  exact Computable₂.mk hm.to_comp

set_option maxHeartbeats 800000 in
theorem familyGraphCut_partrec : Partrec familyGraphCut := by
  have hb : Partrec₂ (fun (x : GraphRequest) (gr : ℕ × ℕ) =>
      (familyWidth x.1).map fun W => graphCut (fieldScale x.1.1.1) x.2.1 x.2.2.1 W x.2.2.2 gr.2) :=
    ((familyWidth_partrec.comp (Computable.fst.comp Computable.fst)).map graphCut_map).to₂
  exact (familyHeights_partrec.comp (Computable.fst.comp Computable.fst)).bind hb

variable {K L α : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Fintype α]
    {a : K} {rel : List Rational.Code} {ps : List FieldCode.Code} {xs : List K} {n : ℕ}

set_option maxHeartbeats 1700000 in
theorem familyGraph_correct (hgen : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤)
    (ha : IsIntegral ℤ a) (hr : Rational.Relation a rel)
    (hx : List.Forall₂ (Represents a) ps xs) (e : K ≃+* L)
    (g : α → K) (hg : ∀ i, g i ≠ 0)
    (hind : ∀ b : α → ℤ, b ≠ 0 → Function.Injective (fun m : ℕ => (∏ j, g j ^ b j) ^ m))
    (S : Fin n → Finset (Option α → ℤ)) (hS : ∀ i, (S i).Nonempty)
    (c : Fin n → (Option α → ℤ) → K)
    (hgmem : ∀ i, g i ∈ xs) (hglen : Fintype.card α ≤ xs.length)
    (hcmem : ∀ i, ∀ u : ↥(S i), c i u.val ∈ xs)
    (hclen : ∑ i, (S i).card ≤ xs.length) (l : ℕ) :
    ∃ d, familyGraphRate ((rel,ps),l) = Part.some d ∧ 0 < (1 : ℚ) / (d : ℚ) ∧
      ∀ P : ℕ, 0 < P → ∀ E C : ℕ,
      ∃ N, familyGraphCut (((rel,ps),P),l,E,C) = Part.some N ∧
      ∃ T : Finset (FinPlace L), (∀ v : FinPlace L, v.resPrime.val ∣ P → v ∈ T) ∧
        (∀ v : FinPlace L, v ∉ T → ∀ u ∈ xs,
          v.abv (e u) ≤ 1 ∧ (u ≠ 0 → v.abv (e u) = 1)) ∧
        ∀ i : Fin n, 1 < ((S i).image (fun w => w ∘ some)).card →
        (∑ u : ↥(S i), (u.val none).natAbs) ≤ E → ∀ m : ℕ, N < m →
        ∀ z : Fin n → L, ∀ hz : ∀ r, z r ≠ 0,
        (∀ r, z r = ∑ u : ↥(S r), e (c r u.val) *
          ((m : L) ^ u.val none * e (∏ j, g j ^ u.val (some j)) ^ m)) →
        ∀ H : ℝ, H ≤ Real.log m + (m : ℝ) * ∑ j, height (g j) →
        (∑ r, projectiveHeight (fun u : ↥(S r) =>
          (m : L) ^ u.val none * e (∏ j, g j ^ u.val (some j)) ^ m)) ≤
          radical (radicalPlaces T m z hz) z + (((l : ℝ) + 1) *
            (Real.log m + (∑ v ∈ T, primeWeight v) + (normalizedLogDiscriminant L +
              (1 / (d : ℝ)) * H)) + C) →
        ∃ v : FinPlace L, v ∉ T ∧ v.valuation L (m : L) = 1 ∧
          (placeOrder v L).ord (z i) = 1 ∧ ∀ r, r ≠ i → (placeOrder v L).ord (z r) = 0 := by
  letI : ∀ r, Nonempty ↥(S r) := fun r => by
    obtain ⟨u,hu⟩ := hS r
    exact ⟨⟨u,hu⟩⟩
  obtain ⟨gr,hgr,hG,hR⟩ := familyHeights_correct (σ := fun i => ↥(S i)) hgen ha hr hx
    g hgmem hglen e.toRingHom (fun i u => c i u.val) hcmem (by simpa using hclen)
  refine ⟨errorDen (fieldScale rel) l gr.1, by simp only [familyGraphRate,hgr,Part.map_some],
    errorDen_pos (fieldScale_pos hgen hr) _ _, ?_⟩
  intro P hP E C
  obtain ⟨W,hW,T,hw,hT,hu⟩ := familyWidth_correct hgen ha hr hx e P hP
  refine ⟨graphCut (fieldScale rel) l E W C gr.2,
    by simp only [familyGraphCut,hgr,hW,Part.bind_some,Part.map_some], T,hT,hu,?_⟩
  intro i hi hdeg m hm
  exact graphCut_isolation hgen ha hr e.toRingHom g hg hind S hS c i hi T
    (fun v hv => graph_units e.toRingHom g hg hgmem S c hcmem v (hu v hv))
    l E W C gr.2 gr.1 m hdeg hR hw hG hm

end Q474.Counter
