import CechGlue
open AlgebraicGeometry CategoryTheory Limits

namespace Bridge434.Cech.Datum.Frame
universe u
noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 1000
variable {S A T P V W : Scheme.{u}} {D : Atlas S} {a : A ⟶ S} {d : Datum D a}
  {b : T ⟶ S} {p : P ⟶ T} (F : d.Frame (p ≫ b))

variable [QuasiCompact p] [Surjective p] [Flat p]

theorem fpqc_glueArrow (m : F.Matching) (g : V ⟶ T) (x : V ⟶ A) (h : g ≫ b = x ≫ a) :
    ∃! r : V ⟶ D.R, ∀ {W : Scheme.{u}} (k : W ⟶ V) (i : W ⟶ P)
      (e : k ≫ g = i ≫ p), k ≫ r =
        F.val i (k ≫ x) (by rw [← Category.assoc, ← e, Category.assoc, h, Category.assoc]) := by
  let q := pullback.fst g p
  let j := pullback.snd g p
  have e : q ≫ g = j ≫ p := pullback.condition
  have hj : j ≫ p ≫ b = (q ≫ x) ≫ a := by
    rw [← Category.assoc, ← e, Category.assoc, h, Category.assoc]
  have compatible : ∀ {Y : Scheme.{u}} (u v : Y ⟶ pullback g p), u ≫ q = v ≫ q →
      u ≫ F.val j (q ≫ x) hj = v ≫ F.val j (q ≫ x) hj := by
    intro Y u v huv
    rw [F.natural, F.natural]
    have hi : (u ≫ j) ≫ p ≫ b = (v ≫ q ≫ x) ≫ a := by
      rw [Category.assoc, hj, ← Category.assoc u (q ≫ x) a, ← Category.assoc u q x, huv, Category.assoc v q x]
    refine Eq.trans ?_ (m (u ≫ j) (v ≫ j) (v ≫ q ≫ x) hi
      (by simp only [Category.assoc, hj]) (by
        rw [Category.assoc, Category.assoc, ← e, ← Category.assoc, huv, Category.assoc]))
    congr 1
    rw [← Category.assoc, huv, Category.assoc]
  obtain ⟨r, hr, hu⟩ := desc_existsUnique q (F.val j (q ≫ x) hj)
    (compatible _ _ pullback.condition)
  refine ⟨r, ?_, fun s hs => hu s (hs q j e)⟩
  intro W k i he
  have eq := congrArg (fun l => pullback.lift k i he ≫ l) hr
  rw [F.natural] at eq
  simpa only [q, j, ← Category.assoc, pullback.lift_fst, pullback.lift_snd] using eq
def fpqc_gluedVal (m : F.Matching) (g : V ⟶ T) (x : V ⟶ A) (h : g ≫ b = x ≫ a) :=
  (F.fpqc_glueArrow m g x h).exists.choose

theorem fpqc_gluedVal_spec (m : F.Matching) (g : V ⟶ T) (x : V ⟶ A)
    (h : g ≫ b = x ≫ a) (k : W ⟶ V) (i : W ⟶ P) (e : k ≫ g = i ≫ p) :
    k ≫ F.fpqc_gluedVal m g x h = F.val i (k ≫ x)
      (by rw [← Category.assoc, ← e, Category.assoc, h, Category.assoc]) :=
  (F.fpqc_glueArrow m g x h).exists.choose_spec k i e

variable [GroupoidLaws D]

def fpqc_glue (m : F.Matching) : d.Frame b where
  val g x h := F.fpqc_gluedVal m g x h
  target g x h := by
    apply (cancel_epi (pullback.fst g p)).mp
    rw [← Category.assoc, F.fpqc_gluedVal_spec m g x h _ _ pullback.condition,
      F.target, Category.assoc]
  natural l g x h := by
    apply (F.fpqc_glueArrow m (l ≫ g) (l ≫ x) (by simp [h])).unique _
      (F.fpqc_glueArrow m (l ≫ g) (l ≫ x) (by simp [h])).exists.choose_spec
    intro Y k i e
    rw [← Category.assoc, F.fpqc_gluedVal_spec m g x h (k ≫ l) i (by rw [Category.assoc, e])]
    congr 1 <;> exact Category.assoc k l x
  changeLift g x y h j := by
    let q := pullback.fst g p
    let i := pullback.snd g p
    have e : q ≫ g = i ≫ p := pullback.condition
    apply (cancel_epi q).mp
    rw [D.pre_join, F.fpqc_gluedVal_spec m g y j q i e]
    refine Eq.trans ?_ (F.changeLift i (q ≫ x) (q ≫ y)
      (by rw [← Category.assoc, ← e, Category.assoc, h, Category.assoc])
      (by rw [← Category.assoc, ← e, Category.assoc, j, Category.assoc]))
    apply join_congr (D := D)
    · exact F.fpqc_gluedVal_spec m g x h q i e
    · exact d.pre_transport q x y _

theorem fpqc_sheaf (m : F.Matching) :
    ∃! G : d.Frame b, G.restrict p rfl = F := by
  refine ⟨F.fpqc_glue m, ?_, ?_⟩
  · apply Frame.ext
    intro V g x h
    have e := F.fpqc_gluedVal_spec m (g ≫ p) x (by rw [Category.assoc, h])
      (𝟙 V) g (Category.id_comp _)
    simpa only [restrict, fpqc_glue, Category.id_comp] using e
  · intro G hG
    apply Frame.ext
    intro V g x h
    apply (F.fpqc_glueArrow m g x h).unique _ (F.fpqc_glueArrow m g x h).exists.choose_spec
    intro W k i e
    rw [G.natural]
    subst F
    dsimp only [restrict]
    congr 1 <;> exact e

#print axioms fpqc_sheaf
end
end Bridge434.Cech.Datum.Frame




