import CrossGaugeIso
import CrossGaugeRatio
import CechEffective

/-!
# Isomorphism of objects presented on different étale covers

Compose two compatible arrows by choosing a local lift to the middle cover.
Compatibility makes the result independent of this choice. Effective étale
descent gives an arrow on the outer overlap. No arithmetic or enumeration
hypothesis is used.
-/
open AlgebraicGeometry CategoryTheory Limits
namespace Bridge434.Cech.CrossIso
noncomputable section
set_option maxHeartbeats 6100000
set_option synthInstance.maxSize 2500
set_option backward.isDefEq.respectTransparency false
variable {S A B C W V : Scheme.{0}} {D : Atlas S} {a : A ⟶ S} {b : B ⟶ S} {c : C ⟶ S}
  {d : Datum D a} {e : Datum D b} {f : Datum D c}

def eval (r : CrossIso d e) (x : W ⟶ A) (y : W ⟶ B) (h : x ≫ a = y ≫ b) :=
  pullback.lift x y h ≫ r.arrow

@[simp] theorem eval_s (r : CrossIso d e) (x : W ⟶ A) (y : W ⟶ B) (h : x ≫ a = y ≫ b) :
    r.eval x y h ≫ D.s = x ≫ d.obj := by
  rw [eval, Category.assoc, r.source, pullback.lift_fst_assoc]
@[simp] theorem eval_t (r : CrossIso d e) (x : W ⟶ A) (y : W ⟶ B) (h : x ≫ a = y ≫ b) :
    r.eval x y h ≫ D.t = y ≫ e.obj := by
  rw [eval, Category.assoc, r.target, pullback.lift_snd_assoc]

theorem pre_eval (r : CrossIso d e) (k : V ⟶ W) (x : W ⟶ A) (y : W ⟶ B)
    (h : x ≫ a = y ≫ b) : k ≫ r.eval x y h = r.eval (k ≫ x) (k ≫ y) (by simp [h]) := by
  unfold eval
  rw [← Category.assoc]
  congr 1
  apply pullback.hom_ext <;> simp

theorem square (r : CrossIso d e) (x x' : W ⟶ A) (y y' : W ⟶ B)
    (h : x ≫ a = y ≫ b) (h' : x' ≫ a = y' ≫ b) (l : x ≫ a = x' ≫ a) :
    D.join (d.transport x x' l) (r.eval x' y' h') (by simp) =
      D.join (r.eval x y h) (e.transport y y' (h.symm.trans (l.trans h'))) (by simp) := by
  have H := r.natural (pullback.lift x y h) (pullback.lift x' y' h') (by simp [l])
  simpa only [CrossSquare, CrossLeft, CrossRight, pullback.lift_fst, pullback.lift_snd,eval] using H

def refl (d : Datum D a) : CrossIso d d where
  arrow := d.arrow
  source := d.source
  target := d.target
  natural i j h := by
    have hi : i ≫ d.arrow = d.transport (i ≫ pullback.fst a a) (i ≫ pullback.snd a a)
        (by rw [Category.assoc, pullback.condition, Category.assoc]) := by
      unfold Datum.transport
      congr 1
      apply pullback.hom_ext <;> simp
    have hj : j ≫ d.arrow = d.transport (j ≫ pullback.fst a a) (j ≫ pullback.snd a a)
        (by rw [Category.assoc, pullback.condition, Category.assoc]) := by
      unfold Datum.transport
      congr 1
      apply pullback.hom_ext <;> simp
    simp only [CrossSquare, CrossLeft, CrossRight, hi, hj, Datum.transport_comp]

variable [GroupoidLaws D]

private theorem flip_square (u v r t : W ⟶ D.R) (hu : u ≫ D.t = t ≫ D.s)
    (hv : r ≫ D.t = v ≫ D.s) (h : D.join u t hu = D.join r v hv) :
    D.join v (t ≫ D.inv) (by
      have hx := congrArg (fun k => k ≫ D.t) h
      simpa using hx.symm) =
    D.join (r ≫ D.inv) u (by
      have hx := congrArg (fun k => k ≫ D.s) h
      simpa using hx.symm) := by
  have hs : u ≫ D.s = r ≫ D.s := by simpa using congrArg (fun k => k ≫ D.s) h
  have H : D.join (r ≫ D.inv) (D.join u t hu) (by simp [hs]) = v := by
    refine Eq.trans (Datum.join_congr (D := D) (h' := by simp) rfl h) ?_
    exact crossRatio_of_join (D := D) r v hv
  refine Eq.trans (Datum.join_congr (D := D) (h' := by simp) H.symm rfl) ?_
  have ee := GroupoidLaws.assoc (D := D) (r ≫ D.inv) u t (by simp [hs]) hu
  refine Eq.trans (Datum.join_congr (D := D) (h' := by simp) ee.symm rfl) ?_
  exact join_divide (D := D) _ _ _

def symm (r : CrossIso d e) : CrossIso e d where
  arrow := r.eval (pullback.snd b a) (pullback.fst b a) pullback.condition.symm ≫ D.inv
  source := by simp
  target := by simp
  natural i j h := by
    have l : (i ≫ pullback.snd b a) ≫ a = (j ≫ pullback.snd b a) ≫ a := by
      rw [Category.assoc, ← pullback.condition, h, Category.assoc, ← pullback.condition]
    have sq := r.square (i ≫ pullback.snd b a) (j ≫ pullback.snd b a)
      (i ≫ pullback.fst b a) (j ≫ pullback.fst b a)
      (by simp only [Category.assoc,pullback.condition])
      (by simp only [Category.assoc,pullback.condition]) l
    simpa only [CrossSquare,CrossLeft,CrossRight,← Category.assoc,pre_eval] using
      flip_square (D := D) _ _ _ _ _ _ sq

/-- Compose using a lift to the intermediate atlas. -/
def via (r : CrossIso d e) (s : CrossIso e f) (x : W ⟶ A) (y : W ⟶ B) (z : W ⟶ C)
    (u : x ≫ a = y ≫ b) (v : y ≫ b = z ≫ c) : W ⟶ D.R :=
  D.join (r.eval x y u) (s.eval y z v) (by simp)

omit [GroupoidLaws D] in
theorem pre_via (r : CrossIso d e) (s : CrossIso e f) (k : V ⟶ W)
    (x : W ⟶ A) (y : W ⟶ B) (z : W ⟶ C) (u : x ≫ a = y ≫ b) (v : y ≫ b = z ≫ c) :
    k ≫ r.via s x y z u v = r.via s (k ≫ x) (k ≫ y) (k ≫ z) (by simp [u]) (by simp [v]) := by
  simp only [via, Atlas.pre_join, pre_eval]

theorem via_square (r : CrossIso d e) (s : CrossIso e f)
    (x x' : W ⟶ A) (y y' : W ⟶ B) (z z' : W ⟶ C)
    (u : x ≫ a = y ≫ b) (v : y ≫ b = z ≫ c) (u' : x' ≫ a = y' ≫ b) (v' : y' ≫ b = z' ≫ c)
    (l : x ≫ a = x' ≫ a) :
    D.join (d.transport x x' l) (r.via s x' y' z' u' v') (by simp [via]) =
      D.join (r.via s x y z u v) (f.transport z z' ((u.trans v).symm.trans (l.trans (u'.trans v'))))
        (by simp [via]) := by
  unfold via
  refine Eq.trans (GroupoidLaws.assoc (D := D) _ _ _ (by simp) _).symm ?_
  refine Eq.trans (Datum.join_congr (D := D) (h' := by simp) (r.square x x' y y' u u' l) rfl) ?_
  refine Eq.trans (GroupoidLaws.assoc (D := D) _ _ _ _ (by simp)) ?_
  refine Eq.trans (Datum.join_congr (D := D) (h' := by simp) rfl
    (s.square y y' z z' v v' (u.symm.trans (l.trans u')))) ?_
  exact (GroupoidLaws.assoc (D := D) _ _ _ _ _).symm

theorem independent (r : CrossIso d e) (s : CrossIso e f)
    (x : W ⟶ A) (y y' : W ⟶ B) (z : W ⟶ C)
    (u : x ≫ a = y ≫ b) (v : y ≫ b = z ≫ c) (u' : x ≫ a = y' ≫ b) (v' : y' ≫ b = z ≫ c) :
    r.via s x y z u v = r.via s x y' z u' v' := by
  have h := r.via_square s x x y y' z z u v u' v' rfl
  have L := GroupoidLaws.left (D := D) (r.via s x y' z u' v')
  have R := GroupoidLaws.right (D := D) (r.via s x y z u v)
  refine Eq.trans R.symm (Eq.trans ?_ L)
  simpa only [Datum.transport_refl, via, ← Category.assoc, Atlas.join_s, Atlas.join_t,
    eval_s, eval_t] using h.symm

variable [Etale b] [Surjective b]

/-- Unique gluing on an arbitrary scheme over the outer overlap. -/
theorem compose_local (r : CrossIso d e) (s : CrossIso e f)
    (x : W ⟶ A) (z : W ⟶ C) (h : x ≫ a = z ≫ c) :
    ∃! t : W ⟶ D.R, ∀ {V : Scheme.{0}} (k : V ⟶ W) (y : V ⟶ B)
      (u : k ≫ x ≫ a = y ≫ b), k ≫ t = r.via s (k ≫ x) y (k ≫ z)
        (by rw [Category.assoc,u]) (by rw [← u,h,Category.assoc]) := by
  let q := pullback.fst (x ≫ a) b
  let y := pullback.snd (x ≫ a) b
  have u : q ≫ x ≫ a = y ≫ b := pullback.condition
  have v : y ≫ b = (q ≫ z) ≫ c := by rw [← u, Category.assoc]; exact congrArg (q ≫ ·) h
  have l : (q ≫ x) ≫ a = y ≫ b := by rw [Category.assoc,u]
  have hh : ∀ {T : Scheme.{0}} (i j : T ⟶ pullback (x ≫ a) b), i ≫ q = j ≫ q →
      i ≫ r.via s (q ≫ x) y (q ≫ z) l v = j ≫ r.via s (q ≫ x) y (q ≫ z) l v := by
    intro T i j he
    simp only [pre_via, ← Category.assoc,he]
    exact r.independent s _ _ _ _ _ _ _ _
  obtain ⟨t, ht, ht'⟩ := etale_desc_existsUnique q (r.via s (q ≫ x) y (q ≫ z) l v)
    (hh _ _ pullback.condition)
  refine ⟨t, ?_, fun t' ht'' => ht' t' (ht'' q y u)⟩
  intro V k y' h'
  have H := congrArg (fun w => pullback.lift k y' h' ≫ w) ht
  simpa only [pre_via,q,y,← Category.assoc,pullback.lift_fst,pullback.lift_snd] using H

/-- Composition descends through a surjective étale middle cover. -/
def trans (r : CrossIso d e) (s : CrossIso e f) : CrossIso d f := by
  let x := pullback.fst a c
  let z := pullback.snd a c
  let q := pullback.fst (x ≫ a) b
  let y := pullback.snd (x ≫ a) b
  have u : q ≫ x ≫ a = y ≫ b := pullback.condition
  refine Classical.choice ?_
  obtain ⟨t, ht⟩ := (r.compose_local s x z pullback.condition).exists
  have hs : t ≫ D.s = x ≫ d.obj := by
    apply (cancel_epi q).mp
    rw [← Category.assoc, show q ≫ t = _ from ht q y u]
    simp [via]
  have he : t ≫ D.t = z ≫ f.obj := by
    apply (cancel_epi q).mp
    rw [← Category.assoc, show q ≫ t = _ from ht q y u]
    simp [via]
  refine ⟨⟨t, hs, he, ?_⟩⟩
  intro W i j h
  let k := pullback.fst (i ≫ x ≫ a) b
  let y' := pullback.snd (i ≫ x ≫ a) b
  have u' : k ≫ i ≫ x ≫ a = y' ≫ b := pullback.condition
  have hi := ht (k ≫ i) y' (by rw [Category.assoc,u'])
  have hj := ht (k ≫ j) y' (by rw [Category.assoc]; exact (congrArg (k ≫ ·) h.symm).trans u')
  apply (cancel_epi k).mp
  rw [crossLeft_pre, crossRight_pre]
  simp only [CrossLeft,CrossRight, hi,hj]
  exact r.via_square s _ _ _ _ _ _ _ _ _ _ _

#print axioms refl
#print axioms symm
#print axioms trans
end
end Bridge434.Cech.CrossIso
