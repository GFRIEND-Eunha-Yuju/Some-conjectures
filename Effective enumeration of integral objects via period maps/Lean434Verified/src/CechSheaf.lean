import CechGlue

open AlgebraicGeometry CategoryTheory Limits

namespace Bridge434.Cech.Datum.Frame
universe u
noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 1000
variable {S A T P V W : Scheme.{u}} {D : Atlas S} {a : A ⟶ S} {d : Datum D a}
  {b : T ⟶ S} {p : P ⟶ T} (F : d.Frame (p ≫ b)) [Etale p] [Surjective p]

def gluedVal (m : F.Matching) (g : V ⟶ T) (x : V ⟶ A) (h : g ≫ b = x ≫ a) :=
  (F.glueArrow m g x h).exists.choose

theorem gluedVal_spec (m : F.Matching) (g : V ⟶ T) (x : V ⟶ A)
    (h : g ≫ b = x ≫ a) (k : W ⟶ V) (i : W ⟶ P) (e : k ≫ g = i ≫ p) :
    k ≫ F.gluedVal m g x h = F.val i (k ≫ x)
      (by rw [← Category.assoc, ← e, Category.assoc, h, Category.assoc]) :=
  (F.glueArrow m g x h).exists.choose_spec k i e

variable [GroupoidLaws D]

def glue (m : F.Matching) : d.Frame b where
  val g x h := F.gluedVal m g x h
  target g x h := by
    apply (cancel_epi (pullback.fst g p)).mp
    rw [← Category.assoc, F.gluedVal_spec m g x h _ _ pullback.condition,
      F.target, Category.assoc]
  natural l g x h := by
    apply (F.glueArrow m (l ≫ g) (l ≫ x) (by simp [h])).unique _
      (F.glueArrow m (l ≫ g) (l ≫ x) (by simp [h])).exists.choose_spec
    intro Y k i e
    rw [← Category.assoc, F.gluedVal_spec m g x h (k ≫ l) i (by rw [Category.assoc, e])]
    congr 1 <;> exact Category.assoc k l x
  changeLift g x y h j := by
    let q := pullback.fst g p
    let i := pullback.snd g p
    have e : q ≫ g = i ≫ p := pullback.condition
    apply (cancel_epi q).mp
    rw [D.pre_join, F.gluedVal_spec m g y j q i e]
    refine Eq.trans ?_ (F.changeLift i (q ≫ x) (q ≫ y)
      (by rw [← Category.assoc, ← e, Category.assoc, h, Category.assoc])
      (by rw [← Category.assoc, ← e, Category.assoc, j, Category.assoc]))
    apply join_congr (D := D)
    · exact F.gluedVal_spec m g x h q i e
    · exact d.pre_transport q x y _

theorem sheaf (m : F.Matching) :
    ∃! G : d.Frame b, G.restrict p rfl = F := by
  refine ⟨F.glue m, ?_, ?_⟩
  · apply Frame.ext
    intro V g x h
    have e := F.gluedVal_spec m (g ≫ p) x (by rw [Category.assoc, h])
      (𝟙 V) g (Category.id_comp _)
    simpa only [restrict, glue, Category.id_comp] using e
  · intro G hG
    apply Frame.ext
    intro V g x h
    apply (F.glueArrow m g x h).unique _ (F.glueArrow m g x h).exists.choose_spec
    intro W k i e
    rw [G.natural]
    subst F
    dsimp only [restrict]
    congr 1 <;> exact e

#print axioms sheaf
end
end Bridge434.Cech.Datum.Frame



