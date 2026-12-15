import GaloisMatchTransition

open AlgebraicGeometry CategoryTheory
namespace Bridge434.Cech.Datum.Frame
noncomputable section

set_option maxHeartbeats 2800000
set_option synthInstance.maxSize 1500
set_option backward.isDefEq.respectTransparency false

variable {S A T W V : Scheme.{0}} {D : Atlas S} [GroupoidLaws D]
  {a : A ⟶ S} [Etale a] [Surjective a] {d : Datum D a}
  {b : T ⟶ S} (F : d.Frame b) (i j : W ⟶ T) (e : j ≫ b = i ≫ b)

def pairArrow : W ⟶ D.R :=
  ((F.restrict j e).principal (F.restrict i rfl)).exists.choose

theorem pairArrow_spec :
    ∃ h : (F.restrict i rfl).CanAct (F.pairArrow i j e),
      (F.restrict i rfl).act (F.pairArrow i j e) h = F.restrict j e :=
  ((F.restrict j e).principal (F.restrict i rfl)).exists.choose_spec

theorem pairArrow_t : F.pairArrow i j e ≫ D.t = i ≫ F.anchor :=
  (((F.restrict i rfl).canAct_iff _).mp (F.pairArrow_spec i j e).choose).trans
    (F.anchor_pull i rfl)

theorem pairArrow_s : F.pairArrow i j e ≫ D.s = j ≫ F.anchor := by
  obtain ⟨h, he⟩ := F.pairArrow_spec i j e
  rw [← (F.restrict i rfl).anchor_act _ h, he, F.anchor_pull]

private theorem pull_action_spec {c : W ⟶ S} (k : W ⟶ T) (hk : k ≫ b = c)
    (G : d.Frame b) (r : T ⟶ D.R) (hr : ∃ h : F.CanAct r, F.act r h = G) :
    ∃ h : (F.restrict k hk).CanAct (k ≫ r),
      (F.restrict k hk).act (k ≫ r) h = G.restrict k hk := by
  obtain ⟨h, rfl⟩ := hr
  exact ⟨by rw [canAct_iff, Category.assoc, (F.canAct_iff r).mp h, F.anchor_pull],
    (F.restrict_act k hk r h).symm⟩

theorem pairArrow_pull (k : V ⟶ W) :
    k ≫ F.pairArrow i j e =
      F.pairArrow (k ≫ i) (k ≫ j) (by rw [Category.assoc, e, Category.assoc]) := by
  have h := (F.restrict i rfl).pull_action_spec k (Category.assoc k i b).symm
    (F.restrict j e) _ (F.pairArrow_spec i j e)
  rw [F.restrict_comp, F.restrict_comp] at h
  exact ((F.restrict (c := (k ≫ i) ≫ b) (k ≫ j) (by rw [Category.assoc, e, Category.assoc])).principal
    (F.restrict (k ≫ i) rfl)).unique h (F.pairArrow_spec (k ≫ i) (k ≫ j)
      (by rw [Category.assoc, e, Category.assoc]))

theorem pairArrow_comp (l : T ⟶ T) (hl : l ≫ b = b) :
    F.pairArrow i (i ≫ l) (by rw [Category.assoc, hl]) = i ≫ F.transition l hl := by
  have h := F.pull_action_spec i rfl (F.restrict l hl) _ (F.transition_spec l hl)
  rw [F.restrict_comp] at h
  exact ((F.restrict (c := i ≫ b) (i ≫ l) (by rw [Category.assoc, hl])).principal
    (F.restrict i rfl)).unique (F.pairArrow_spec i (i ≫ l) (by rw [Category.assoc, hl])) h

#print axioms pairArrow_pull
#print axioms pairArrow_comp
end
end Bridge434.Cech.Datum.Frame
