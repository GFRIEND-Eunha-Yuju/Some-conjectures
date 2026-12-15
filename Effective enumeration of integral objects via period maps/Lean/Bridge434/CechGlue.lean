import CechPull
import CechEffective

open AlgebraicGeometry CategoryTheory Limits

namespace Bridge434.Cech.Datum.Frame
universe u
noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 1000
variable {S A T P V W : Scheme.{u}} {D : Atlas S} {a : A ⟶ S} {d : Datum D a}
  {b : T ⟶ S} {p : P ⟶ T} (F : d.Frame (p ≫ b))

def Matching : Prop :=
  ∀ {W : Scheme.{u}} (i j : W ⟶ P) (x : W ⟶ A)
    (hi : i ≫ p ≫ b = x ≫ a) (hj : j ≫ p ≫ b = x ≫ a),
    i ≫ p = j ≫ p → F.val i x hi = F.val j x hj

variable [Etale p] [Surjective p]

theorem glueArrow (m : F.Matching) (g : V ⟶ T) (x : V ⟶ A) (h : g ≫ b = x ≫ a) :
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
  obtain ⟨r, hr, hu⟩ := etale_desc_existsUnique q (F.val j (q ≫ x) hj)
    (compatible _ _ pullback.condition)
  refine ⟨r, ?_, fun s hs => hu s (hs q j e)⟩
  intro W k i he
  have eq := congrArg (fun l => pullback.lift k i he ≫ l) hr
  rw [F.natural] at eq
  simpa only [q, j, ← Category.assoc, pullback.lift_fst, pullback.lift_snd] using eq

end
end Bridge434.Cech.Datum.Frame


