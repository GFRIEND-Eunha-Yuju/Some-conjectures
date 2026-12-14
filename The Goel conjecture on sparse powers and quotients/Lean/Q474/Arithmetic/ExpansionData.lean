import Q474.Counter.PatchCut
import Q474.Counter.PatchWidth
import Q474.Arithmetic.ExpansionGap

namespace Q474.Arithmetic
open Q474.Geometry Q474.Counter Q474.Decision Q474.Decision.FieldCode
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Effective
open scoped NumberField Classical
noncomputable section

theorem can_expansion_heights :
    Can (INPUT u : GraphFamily, ALL _ : ∃ w, familyHeights u = Part.some w,
      FIND w, familyHeights u = Part.some w) := by
  apply can_iff_partrec.mpr
  refine ⟨familyHeights,familyHeights_partrec,?_⟩
  rintro u ⟨w,hw⟩
  exact ⟨w,Part.eq_some_iff.mp hw,hw⟩

theorem effective_expansion_den :
    Eff (fun z : ℕ × ℕ × ℕ => errorDen z.1 z.2.1 z.2.2) :=
  eff_iff_computable.mpr errorDen_primrec.to_comp

theorem effective_expansion_graphCut :
    Eff (fun z : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ =>
      graphCut z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2) :=
  eff_iff_computable.mpr graphCut_primrec.to_comp

variable {K L ι : Type} [Field K] [Field L] [Fintype ι] {n : ℕ}
  [NumberField K] [NumberField L]
local notation "A" => AddMonoidAlgebra K (Option ι → ℤ)

def ExpansionData (a : K) (rel : List Rational.Code) (g : ι → K)
    (p : Fin n → A) (c : K) (w : List FieldCode.Code × ℕ × ℕ) : Prop :=
  (∃ xs, List.Forall₂ (Represents a) w.1 (c :: xs) ∧ PatchListing g p xs) ∧
    familyHeights (rel,w.1) = Part.some w.2

theorem expansion_data_bounds {a : K} {rel : List Rational.Code} {ps : List FieldCode.Code}
    {xs : List K} (hgen : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤)
    (ha : IsIntegral ℤ a) (hr : Rational.Relation a rel)
    (e : K ≃+* L) (g : ι → K) (p : Fin n → A) (hp : ∀ i, p i ≠ 0)
    (c : K) (hps : List.Forall₂ (Represents a) ps (c :: xs)) (hx : PatchListing g p xs) :
    ∃ gr, familyHeights (rel,ps) = Part.some gr ∧ (∑ j, height (g j)) ≤ (gr.1 : ℝ) ∧
      (∑ i, localCost (coeffError (fun u : ↥(p i).coeff.support => e ((p i).coeff u.val)))) ≤
        (gr.2 : ℝ) ∧ height (e c) ≤ (gr.1 : ℝ) := by
  letI : ∀ i, Nonempty ↥(p i).coeff.support := fun i => by
    obtain ⟨u,hu⟩ := Finsupp.support_nonempty_iff.mpr
      (fun h => hp i (AddMonoidAlgebra.coeff_eq_zero.mp h))
    exact ⟨⟨u,hu⟩⟩
  obtain ⟨gr,hgr,hG,hR⟩ := familyHeights_correct (σ := fun i => ↥(p i).coeff.support)
    hgen ha hr hps g (fun j => List.mem_cons_of_mem _ (hx.1 j (Finset.mem_univ j)))
    (hx.2.1.trans (Nat.le_succ _)) e.toRingHom (fun i u => (p i).coeff u.val)
    (fun i u => List.mem_cons_of_mem _ (hx.2.2.1 i (Finset.mem_univ i) u.val u.property))
    (by simpa only [Fintype.card_coe,List.length_cons] using hx.2.2.2.trans (Nat.le_succ _))
  refine ⟨gr,hgr,hG,hR,?_⟩
  obtain ⟨dy,he,hD,hY,hi,hb⟩ := familyData_correct hgen ha hr hps
  have h := height_of_family_data hD hY c (hi c List.mem_cons_self) (hb c List.mem_cons_self)
  have h' : height (e c) = height c := affineHeight_map e.toRingHom (fun _ : Unit => c)
  simp only [familyHeights,he,Part.map_some,hps.length_eq,Part.some_inj] at hgr
  rw [← hgr,h']
  exact h.trans (Nat.cast_le.mpr (Nat.le_mul_of_pos_left _ (Nat.succ_pos xs.length)))

set_option maxHeartbeats 1600000 in
theorem effective_expansion_data :
    Can (ALL (ι K : Type) [Fintype ι] [Field K] [NumberField K] [ERep ι] [ERep K],
      finData ι ⟶ₑ enumField K ⟶ₑ
      INPUT (a : K) (rel : List Rational.Code) (g : ι → K)
        (n : ℕ) (p : Fin n → AddMonoidAlgebra K (Option ι → ℤ)) (c : K),
      ALL (_ : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤)
        (_ : IsIntegral ℤ a) (_ : Rational.Relation a rel) (_ : ∀ i, p i ≠ 0),
      FIND w : List FieldCode.Code × ℕ × ℕ, ExpansionData a rel g p c w) := by
  eff_intro' ι K a rel g n p c hgen ha hr hp
  eff_obtain xs hx := effective_patchListing ι K g n p
  · eff
  · eff
  · eff
  · eff
  · eff
  eff_obtain ps hps := effective_patch_codes K a rel (c :: xs) hgen hr
  · eff
  · eff
  · eff
  · eff
  obtain ⟨gr,hgr,_⟩ := expansion_data_bounds hgen ha hr (RingEquiv.refl K) g p hp c hps hx
  eff_obtain r hr' := can_expansion_heights (rel,ps) ⟨gr,hgr⟩
  · eff
  eff_use (ps,r)
  · eff
  exact ⟨⟨xs,hps,hx⟩,hr'⟩

end
end Q474.Arithmetic
