import Q474.Arithmetic.ExpansionData
import Q474.Arithmetic.ExpansionPatch
import Q474.Arithmetic.ExpansionGraph

namespace Q474.Arithmetic
open Q474.Geometry Q474.Counter Q474.Decision Q474.Decision.FieldCode
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Effective
open scoped NumberField Classical
noncomputable section
variable {K ι : Type} [Field K] [Fintype ι] {n : ℕ} [NumberField K]
local notation "A" => AddMonoidAlgebra K (Option ι → ℤ)

def expansionMultiplicity (d : Fin n → ℕ) := (∑ i, d i) + 1

def expansionDegree (x : A) := ∑ u ∈ x.coeff.support, (u none).natAbs

theorem expansion_scale_pos {a : K} {rel : List Rational.Code}
    (hgen : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤)
    (hr : Rational.Relation a rel) (d : Fin n → ℕ) :
    0 < expansionScale (expansionMultiplicity d) rel.length := by
  have hn : Module.finrank ℚ K = rel.length := by
    rw [Module.finrank_eq_card_basis (generatorBasis a hgen), Fintype.card_fin,hr.1]
  have h : 0 < rel.length := hn ▸ Module.finrank_pos (R := ℚ) (M := K)
  unfold expansionScale expansionMultiplicity
  positivity

set_option maxHeartbeats 2100000 in
theorem expansion_bound {a : K} {rel : List Rational.Code}
    (hgen : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤)
    (ha : IsIntegral ℤ a) (hr : Rational.Relation a rel)
    (g : ι → K) (hg : ∀ j, g j ≠ 0)
    (p : Fin n → A) (hp : ∀ i, p i ≠ 0) (d : Fin n → ℕ)
    (b : Option ι → ℤ) (c : K) (hc : c ≠ 0)
    (x : A) (hx : x = AddMonoidAlgebra.single b c * ∏ i, p i ^ d i)
    (w : List FieldCode.Code × ℕ × ℕ) (hw : ExpansionData a rel g p c w)
    (l P C B W : ℕ) (hP : 0 < P)
    (hW : familyWidth ((rel,w.1),P) = Part.some W)
    (htail : PatchTailExists g hg p l
      (errorDen (expansionScale (expansionMultiplicity d) rel.length) l w.2.1) P C B) :
    TorusExpansionCut g hg x (max B (graphCut (expansionScale (expansionMultiplicity d)
      rel.length) l (2 * expansionDegree x) W C (w.2.2 + w.2.1))) := by
  obtain @⟨L,instField,instNumber,e,hgraph⟩ := htail
  obtain ⟨⟨xs,hps,hxs⟩,hgr⟩ := hw
  obtain ⟨gr,hgr',hG,hR,hc'⟩ := expansion_data_bounds hgen ha hr e g p hp c hps hxs
  have he : gr = w.2 := Part.some_inj.mp (hgr'.symm.trans hgr)
  subst gr
  obtain ⟨W',hW',T,ht,hT,hu⟩ := familyWidth_correct hgen ha hr hps e P hP
  have he' : W' = W := Part.some_inj.mp (hW'.symm.trans hW)
  subst W'
  have hk : Module.finrank ℚ L = rel.length := by
    let f : K ≃ₗ[ℚ] L := { e.toAddEquiv with
      map_smul' := fun q x => by simp [Algebra.smul_def] }
    rw [← f.finrank_eq,Module.finrank_eq_card_basis (generatorBasis a hgen),
      Fintype.card_fin,hr.1]
  refine expansion_patch e g hg p hp d b c hc x hx (expansionMultiplicity d) rel.length l
    (expansionDegree x) W C w.2.2 w.2.1 B P (Nat.succ_pos _) ?_ hk hP T hT ?_ ?_
    hR hc' ht hG hgraph
  · intro i
    exact (Finset.single_le_sum (f := d) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans
      (Nat.le_succ _)
  · intro v hv
    exact ⟨fun i u => (hu v hv _ (List.mem_cons_of_mem _
      (hxs.2.2.1 i (Finset.mem_univ i) u.val u.property))).1,
      fun j => (hu v hv _ (List.mem_cons_of_mem _ (hxs.1 j (Finset.mem_univ j)))).2 (hg j)⟩
  · intro u hu
    exact Finset.single_le_sum (f := fun v : Option ι → ℤ => (v none).natAbs)
      (fun _ _ => Nat.zero_le _) hu

end
end Q474.Arithmetic
