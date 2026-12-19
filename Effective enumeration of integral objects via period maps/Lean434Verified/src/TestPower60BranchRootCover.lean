import TestPower60BranchRoots
import TestPower60CyclicCover
import TestPower60Single

/-! # Taking the prescribed roots simultaneously

The induction retains the *representing* cover for each single label and
never replaces the resulting ideals by their radicals. -/
noncomputable section
namespace Q478.Power60
open AlgebraicGeometry CategoryTheory Scheme.IdealSheafData
open OAI.NumberTheory.Transcendence
open scoped Classical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000
set_option synthInstance.maxSize 8200
set_option synthInstance.maxHeartbeats 650000

variable {X : Scheme.{0}} {ι : Type} {f : X ⟶ Sp ℂ} {D : ι → X.IdealSheafData}
    {m : ℕ} {M : ι → X.Line} {s : ι → X.Raw}

lemma root_tower_exists [IsProjective f] (snc : f.SNC D) (hm : 0 < m)
    (sec : ∀ i, (M i ^ m).Reg (s i) ∧ ∀ x, (D i).stalk x = Ideal.span {s i x})
    (w : Finset ι) : ∃ (Y : Scheme.{0}) (p : Y ⟶ X) (E : ι → Y.IdealSheafData),
      RootTower f D M m s p E w := by
  induction w using Finset.induction_on with
  | empty => exact ⟨X,𝟙 X,D,.base⟩
  | @insert k w fresh ih =>
    obtain ⟨Y,p,E,prev⟩ := ih
    obtain ⟨_,_,_,pr,old⟩ := prev.properties snc
    have below : (D k).comap p = E k := by rw [prev.mult, ite_eq_right fresh]
    have hs := (sec k).1.pull p
    rw [map_pow] at hs
    have hk (y : Y) : (E k).stalk y = Ideal.span {p.rawMap (s k) y} := by
      rw [← below, stalk_comap, (sec k).2, Ideal.map_span, Set.image_singleton, p.rawMap_apply]
    obtain ⟨Z,q,t,rep,props⟩ := Cyclic.exists_root_cover hs
    obtain ⟨hf,hl,hq⟩ := props hm
    obtain ⟨T,cut,above,snc'⟩ := rep.single hm hs old k hk
    let R : ι → Z.IdealSheafData := Function.update (fun i ↦ (E i).comap q) k T
    have eq : R k = T := Function.update_self ..
    refine ⟨Z,q ≫ p,R,.step prev fresh pr old hf hl hq rep below ?_ ?_ ?_ snc'⟩
    · rw [eq,above]
    · rw [eq]; exact cut
    · intro i hi; simp only [R, Function.update_of_ne hi]

variable [Fintype ι] {U : X.Line} {b : ι → ℕ} {a : X.Raw}

theorem Branch.root_cover [IsProjective f] (h : Branch f U m D b a) :
    ∃ (Y : Scheme.{0}) (p : Y ⟶ X), IsFinite p ∧ Flat p ∧ Surjective p ∧
      IsProjective (p ≫ f) ∧ AuxTower f D m p ∧
      Branch (p ≫ f) (p.lineMap U) m (fun i ↦ (D i).comap p) b (p.rawMap a) ∧
      ∃ (M : ι → Y.Line) (s : ι → Y.Raw) (Z : Scheme.{0}) (q : Z ⟶ Y)
        (E : ι → Z.IdealSheafData),
        (∀ i, (M i ^ m).Reg (s i) ∧ ∀ y, ((D i).comap p).stalk y = Ideal.span {s i y}) ∧
        RootTower (p ≫ f) (fun i ↦ (D i).comap p) M m s q E Finset.univ ∧
        IsFinite q ∧ Flat q ∧ Surjective q ∧ IsProjective (q ≫ p ≫ f) ∧
        (q ≫ p ≫ f).SNC E ∧ (∀ i, (D i).comap (q ≫ p) = E i ^ m) ∧
        ∀ i, ∃ t : Z.Raw, Cyclic.Root (M i) m (s i) q t ∧
          ∀ z, (E i).stalk z = Ideal.span {t z} := by
  obtain ⟨Y,p,hp,fp,sp,pr,aux,h',M,s,sec⟩ := h.prepare
  obtain ⟨Z,q,E,roots⟩ := root_tower_exists h'.snc (Nat.zero_lt_of_lt h.order) sec Finset.univ
  obtain ⟨hq,fq,sq,pr',snc⟩ := roots.properties h'.snc
  refine ⟨Y,p,hp,fp,sp,pr,aux,h',M,s,Z,q,E,sec,roots,hq,fq,sq,pr',snc,?_,
    fun i ↦ roots.sections i (Finset.mem_univ i)⟩
  intro i
  rw [comap_comp,roots.mult i,ite_eq_left (Finset.mem_univ _)]

#print axioms root_tower_exists
#print axioms Branch.root_cover
end Q478.Power60
