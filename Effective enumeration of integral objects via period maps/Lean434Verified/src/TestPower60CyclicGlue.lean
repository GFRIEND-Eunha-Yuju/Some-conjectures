import TestPower60CyclicDescent

/-! Relative gluing of root charts. Transition morphisms are forced by the
universal property, so no choices of compatible local frames are needed. -/
noncomputable section
namespace Q478.Power60.Cyclic
open AlgebraicGeometry CategoryTheory Limits OAI.NumberTheory.Transcendence
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

variable {X : Scheme.{0}} {M : X.Line} {m : ℕ} {s : X.Raw}
  (𝒰 : Scheme.OpenCover.{0,0} X) [Category.{0} 𝒰.I₀] [𝒰.LocallyDirected]
  {Z : 𝒰.I₀ → Scheme.{0}} {p : ∀ i, Z i ⟶ 𝒰.X i} {t : ∀ i, (Z i).Raw}
  (h : ∀ i, Represents ((𝒰.f i).lineMap M) m ((𝒰.f i).rawMap s) (p i) (t i))

include h in
lemma transition_exists {i j : 𝒰.I₀} (e : i ⟶ j) :
    ∃! v : Z i ⟶ Z j, v ≫ p j = p i ≫ 𝒰.trans e ∧ v.rawMap (t j) = t i := by
  apply (h j).lift
  rw [← root_comp_iff, Category.assoc, 𝒰.trans_map, root_comp_iff]
  exact (h i).root

/-- The unique transition preserving the actual roots. -/
def transition {i j : 𝒰.I₀} (e : i ⟶ j) : Z i ⟶ Z j :=
  (transition_exists 𝒰 h e).choose

lemma transition_over {i j : 𝒰.I₀} (e : i ⟶ j) :
    transition 𝒰 h e ≫ p j = p i ≫ 𝒰.trans e :=
  (transition_exists 𝒰 h e).choose_spec.1.1

lemma transition_root {i j : 𝒰.I₀} (e : i ⟶ j) :
    (transition 𝒰 h e).rawMap (t j) = t i :=
  (transition_exists 𝒰 h e).choose_spec.1.2

lemma transition_isPullback {i j : 𝒰.I₀} (e : i ⟶ j) :
    IsPullback (transition 𝒰 h e) (p i) (p j) (𝒰.trans e) := by
  refine (h j).isPullback ?_ (transition_over 𝒰 h e) (transition_root 𝒰 h e)
  rw [← MonoidHom.comp_apply, ← Scheme.Hom.comp_lineMap, ← RingHom.comp_apply,
    ← Scheme.Hom.comp_rawMap, 𝒰.trans_map]
  exact h i

/-- The full cocycle is a consequence of uniqueness on test schemes. -/
def gluingData : 𝒰.RelativeGluingData where
  functor := {
    obj := Z
    map := fun e ↦ transition 𝒰 h e
    map_id := by
      intro i
      apply (h i).hom_ext
      · rw [transition_over, 𝒰.trans_id, Category.comp_id, Category.id_comp]
      · rw [transition_root, Scheme.Hom.id_rawMap]; rfl
    map_comp := by
      intro i j k e e'
      apply (h k).hom_ext
      · rw [transition_over, 𝒰.trans_comp, Category.assoc, transition_over,
          ← Category.assoc (transition 𝒰 h e), transition_over, Category.assoc]
      · rw [transition_root, Scheme.Hom.comp_rawMap, RingHom.comp_apply,
          transition_root, transition_root] }
  natTrans := {
    app := p
    naturality := fun _ _ e ↦ transition_over 𝒰 h e }
  equifibered := fun _ _ e ↦ transition_isPullback 𝒰 h e

variable [Quiver.IsThin 𝒰.I₀]

/-- The glued object carries a single universal section with exactly the given restrictions. -/
lemma represents_glued :
    let d := gluingData 𝒰 h
    ∃ a : d.glued.Raw, Represents M m s d.toBase a ∧
      ∀ i, (colimit.ι d.functor i).rawMap a = t i := by
  let d := gluingData 𝒰 h
  obtain ⟨a, ha⟩ := glue_raw d.cover t (fun e ↦ transition_root 𝒰 h e)
  have ea (i : 𝒰.I₀) : (colimit.ι d.functor i).rawMap a = t i := ha i
  refine ⟨a, represents_of_cover 𝒰 ?_ ?_, ea⟩
  · apply root_of_cover d.cover
    intro i
    change Root M m s (colimit.ι d.functor i ≫ d.toBase) ((colimit.ι d.functor i).rawMap a)
    rw [ea, d.ι_toBase, root_comp_iff]
    exact (h i).root
  · intro i
    refine ⟨_, _, _, (d.isPullback_natTrans_ι_toBase i).flip, ?_⟩
    rw [ea]
    exact h i

/-- A property Zariski-local on the target descends from the same charts. -/
lemma property_glued (P : MorphismProperty Scheme.{0}) [IsZariskiLocalAtTarget P]
    (hp : ∀ i, P (p i)) : P (gluingData 𝒰 h).toBase := by
  let d := gluingData 𝒰 h
  apply IsZariskiLocalAtTarget.of_openCover (P := P) 𝒰
  intro i
  rw [Scheme.Cover.pullbackHom, ← (d.isPullback_natTrans_ι_toBase i).flip.isoPullback_inv_snd,
    P.cancel_left_of_respectsIso]
  exact hp i

#print axioms transition_isPullback
#print axioms represents_glued
#print axioms property_glued
end Q478.Power60.Cyclic
