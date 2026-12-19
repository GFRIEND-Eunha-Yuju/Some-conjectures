import TestPower60BranchDivide
import TestPower60Branch

/-! # A tower of auxiliary covers with fixed boundary

The same morphism works for any finite list of line bundles. We preserve
pullbacks of the given boundary as schemes, not just their supports. -/
noncomputable section
namespace Q478.Power60
open AlgebraicGeometry CategoryTheory Scheme.IdealSheafData
open OAI.NumberTheory.Transcendence
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2700000
set_option synthInstance.maxSize 7800
set_option synthInstance.maxHeartbeats 650000

variable {X Y Z : Scheme.{0}} {ι κ : Type} {f : X ⟶ Sp ℂ} {D : ι → X.IdealSheafData}
    {m : ℕ} {p : Y ⟶ X} {q : Z ⟶ Y}

/-- All intermediate maps and auxiliary systems remain available by induction. -/
inductive AuxTower (f : X ⟶ Sp ℂ) (D : ι → X.IdealSheafData) (m : ℕ) :
    {Y : Scheme.{0}} → (Y ⟶ X) → Prop
  | base : AuxTower f D m (𝟙 X)
  | step {Y Z : Scheme.{0}} {p : Y ⟶ X} {q : Z ⟶ Y} (prev : AuxTower f D m p)
      (pr : IsProjective (p ≫ f)) (hf : IsFinite q) (hl : Flat q) (hs : Surjective q)
      (cover : AuxStep (p ≫ f) (fun i ↦ (D i).comap p) m q) : AuxTower f D m (q ≫ p)

theorem aux_divide_finset [IsProjective f] (h : f.SNC D) (hm : 0 < m) (L : κ → X.Line)
    (s : Finset κ) : ∃ (Y : Scheme.{0}) (p : Y ⟶ X), IsFinite p ∧ Flat p ∧ Surjective p ∧
      IsProjective (p ≫ f) ∧ (p ≫ f).SNC (fun i ↦ (D i).comap p) ∧ AuxTower f D m p ∧
      ∀ k ∈ s, ∃ M : Y.Line, (p.lineMap (L k)).Isomorphic (M ^ m) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨X,𝟙 X,inferInstance,inferInstance,inferInstance,by simpa,?_,.base,by simp⟩
    simpa using h
  | @insert k s _ ih =>
    obtain ⟨Y,p,hp,fp,sp,pr,snc,tower,prev⟩ := ih
    obtain ⟨Z,q,hq,fq,sq,pr',snc',step,M,e⟩ := aux_divide snc hm (p.lineMap (L k))
    refine ⟨Z,q ≫ p,inferInstance,inferInstance,inferInstance,by rw [Category.assoc]; exact pr',
      ?_,.step tower pr hq fq sq step,?_⟩
    · simpa only [Category.assoc,comap_comp] using snc'
    intro j hj
    rw [Scheme.Hom.comp_lineMap,MonoidHom.comp_apply]
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact ⟨M,e⟩
    obtain ⟨N,en⟩ := prev j hj
    exact ⟨q.lineMap N,by rw [← map_pow]; exact en.pull q⟩

variable [Fintype ι] {U : X.Line} {b : ι → ℕ} {a : X.Raw}

/-- Preservation of the actual weighted equation and of affineness. -/
lemma Branch.pull [IsFinite p] (h : Branch f U m D b a)
    (snc : (p ≫ f).SNC (fun i ↦ (D i).comap p)) :
    Branch (p ≫ f) (p.lineMap U) m (fun i ↦ (D i).comap p) b (p.rawMap a) := by
  refine ⟨h.order,snc,h.degrees,by rw [← map_pow]; exact h.reg.pull p,?_,?_⟩
  · intro y
    have eq : (∏ i, (D i).comap p ^ b i) =
        (∏ i, D i ^ b i).comap p := by
      simp only [comap_prod,comap_pow]
    rw [eq,stalk_comap,h.weighted,Ideal.map_span,Set.image_singleton]
    rfl
  · rw [← h.reg.preimage_unitOpen p]; exact h.affine.preimage p

#print axioms aux_divide_finset
#print axioms Branch.pull
end Q478.Power60
