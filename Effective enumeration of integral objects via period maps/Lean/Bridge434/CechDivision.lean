import CechTorsor
import CechEffective

open AlgebraicGeometry CategoryTheory Limits

namespace Bridge434.Cech
universe u
noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 1000

variable {S A T V W : Scheme.{u}} {D : Atlas S}

def Atlas.divide (D : Atlas S) (r q : V ⟶ D.R) (h : r ≫ D.t = q ≫ D.t) :=
  D.join r (q ≫ D.inv) (by simp [h])

theorem Atlas.divide_congr {r s r' s' : V ⟶ D.R}
    {h : r ≫ D.t = s ≫ D.t} {h' : r' ≫ D.t = s' ≫ D.t}
    (er : r = r') (es : s = s') : D.divide r s h = D.divide r' s' h' := by
  subst r'
  subst s'
  rfl

theorem Atlas.pre_divide (D : Atlas S) (k : W ⟶ V) (r q : V ⟶ D.R)
    (h : r ≫ D.t = q ≫ D.t) :
    k ≫ D.divide r q h = D.divide (k ≫ r) (k ≫ q) (by simp [h]) := by
  unfold Atlas.divide
  rw [D.pre_join]
  congr 1

variable [GroupoidLaws D]

theorem divide_join (r q : V ⟶ D.R) (h : r ≫ D.t = q ≫ D.t) :
    D.join (D.divide r q h) q (by simp [Atlas.divide]) = r := by
  unfold Atlas.divide
  rw [GroupoidLaws.assoc] <;> try simp
  refine Eq.trans ?_ (GroupoidLaws.right (D := D) r)
  congr 1
  rw [GroupoidLaws.inverse', ← Category.assoc, ← h, Category.assoc]

theorem join_divide (r q : V ⟶ D.R) (h : r ≫ D.t = q ≫ D.s) :
    D.divide (D.join r q h) q (by simp) = r := by
  unfold Atlas.divide
  rw [GroupoidLaws.assoc] <;> try simp
  refine Eq.trans ?_ (GroupoidLaws.right (D := D) r)
  congr 1
  rw [GroupoidLaws.inverse, ← Category.assoc, ← h, Category.assoc]

theorem divide_cancel_right (r q c : V ⟶ D.R)
    (h : r ≫ D.t = c ≫ D.s) (j : q ≫ D.t = c ≫ D.s) :
    D.divide (D.join r c h) (D.join q c j) (by simp) =
      D.divide r q (h.trans j.symm) := by
  refine Eq.trans ?_ (join_divide (D := D) (D.divide r q (h.trans j.symm))
    (D.join q c j) (by simp [Atlas.divide]))
  congr 1
  refine Eq.trans ?_ (GroupoidLaws.assoc (D := D) (D.divide r q (h.trans j.symm))
    q c (by simp [Atlas.divide]) j)
  congr 1 <;> exact (divide_join (D := D) r q (h.trans j.symm)).symm

namespace Datum.Frame
variable {a : A ⟶ S} {b : T ⟶ S} {d : Datum D a} (F G : d.Frame b)

def localDivision (g : V ⟶ T) (x : V ⟶ A) (h : g ≫ b = x ≫ a) :=
  D.divide (F.val g x h) (G.val g x h) (by rw [F.target, G.target])

theorem localDivision_change (g : V ⟶ T) (x y : V ⟶ A)
    (h : g ≫ b = x ≫ a) (j : g ≫ b = y ≫ a) :
    F.localDivision G g x h = F.localDivision G g y j := by
  unfold localDivision
  refine Eq.trans (divide_cancel_right (D := D) (F.val g x h) (G.val g x h)
    (d.transport x y (h.symm.trans j)) (by rw [F.target, d.transport_s])
    (by rw [G.target, d.transport_s])).symm ?_
  apply Atlas.divide_congr (D := D)
  · exact F.changeLift g x y h j
  · exact G.changeLift g x y h j

theorem localDivision_pre (k : W ⟶ V) (g : V ⟶ T) (x : V ⟶ A)
    (h : g ≫ b = x ≫ a) :
    k ≫ F.localDivision G g x h = F.localDivision G (k ≫ g) (k ≫ x) (by simp [h]) := by
  unfold localDivision
  rw [D.pre_divide]
  apply Atlas.divide_congr (D := D)
  · exact F.natural k g x h
  · exact G.natural k g x h

theorem division_unique [EffectiveEpi (pullback.fst b a)] :
    ∃! r : T ⟶ D.R, ∀ {V : Scheme.{u}} (g : V ⟶ T) (x : V ⟶ A)
      (h : g ≫ b = x ≫ a), g ≫ r = F.localDivision G g x h := by
  let p := pullback.fst b a
  let z := pullback.snd b a
  have hz : p ≫ b = z ≫ a := pullback.condition
  have compatible : ∀ {V : Scheme.{u}} (i j : V ⟶ pullback b a), i ≫ p = j ≫ p →
      i ≫ F.localDivision G p z hz = j ≫ F.localDivision G p z hz := by
    intro V i j he
    rw [localDivision_pre, localDivision_pre]
    simpa only [he] using F.localDivision_change G (j ≫ p) (i ≫ z) (j ≫ z)
      (by rw [← he, Category.assoc, hz, Category.assoc]) (by simp [hz])
  obtain ⟨r, hr, hu⟩ := desc_existsUnique p (F.localDivision G p z hz)
    (compatible _ _ pullback.condition)
  refine ⟨r, ?_, fun q hq => hu q (hq p z hz)⟩
  intro V g x h
  have e := congrArg (fun l => pullback.lift g x h ≫ l) hr
  try dsimp only at e
  rw [localDivision_pre] at e
  simpa only [p, z, ← Category.assoc, pullback.lift_fst, pullback.lift_snd] using e

end Datum.Frame
end
end Bridge434.Cech





