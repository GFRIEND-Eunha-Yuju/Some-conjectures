import CechPrincipal
import CechEquivariant

open AlgebraicGeometry CategoryTheory
namespace Bridge434.Cech.Datum.Frame
universe u
noncomputable section

set_option maxHeartbeats 2800000
set_option synthInstance.maxSize 1500
set_option backward.isDefEq.respectTransparency false

variable {S A T : Scheme.{u}} {D : Atlas S} [GroupoidLaws D]
  {a : A ⟶ S} [Etale a] [Surjective a] {d : Datum D a}
  {b : T ⟶ S} (F : d.Frame b)

def transition (k : T ⟶ T) (hk : k ≫ b = b) : T ⟶ D.R :=
  ((F.restrict k hk).principal F).exists.choose

theorem transition_spec (k : T ⟶ T) (hk : k ≫ b = b) :
    ∃ h : F.CanAct (F.transition k hk), F.act (F.transition k hk) h = F.restrict k hk :=
  ((F.restrict k hk).principal F).exists.choose_spec

theorem transition_t (k : T ⟶ T) (hk : k ≫ b = b) :
    F.transition k hk ≫ D.t = F.anchor :=
  (F.canAct_iff _).mp (F.transition_spec k hk).choose

theorem transition_s (k : T ⟶ T) (hk : k ≫ b = b) :
    F.transition k hk ≫ D.s = k ≫ F.anchor := by
  obtain ⟨h, e⟩ := F.transition_spec k hk
  rw [← F.anchor_act _ h, e, F.anchor_pull]

private theorem compose_actions (G H : d.Frame b) (r s : T ⟶ D.R)
    (hr : ∃ h : F.CanAct r, F.act r h = G)
    (hs : ∃ h : G.CanAct s, G.act s h = H)
    (e : s ≫ D.t = r ≫ D.s) :
    ∃ h : F.CanAct (D.join s r e), F.act (D.join s r e) h = H := by
  obtain ⟨h, rfl⟩ := hr
  obtain ⟨j, rfl⟩ := hs
  exact ⟨_, (F.act_comp r s h e).symm⟩

theorem transition_comp (k l : T ⟶ T) (hk : k ≫ b = b) (hl : l ≫ b = b) :
    F.transition (k ≫ l) (by rw [Category.assoc, hl, hk]) =
      D.join (k ≫ F.transition l hl) (F.transition k hk)
        (by rw [Category.assoc, F.transition_t, F.transition_s]) := by
  symm
  apply ((F.restrict (k ≫ l) (by rw [Category.assoc, hl, hk])).principal F).unique _
    ((F.restrict (k ≫ l) (by rw [Category.assoc, hl, hk])).principal F).exists.choose_spec
  refine F.compose_actions (F.restrict k hk) _ _ _ (F.transition_spec k hk) ?_ _
  obtain ⟨h, e⟩ := F.transition_spec l hl
  have he := congrArg (fun G : d.Frame b => G.restrict k hk) e
  rw [F.restrict_act, F.restrict_comp] at he
  exact ⟨by rw [canAct_iff, Category.assoc, F.transition_t, F.anchor_pull], he⟩

theorem transition_id :
    F.transition (𝟙 T) (Category.id_comp b) = F.anchor ≫ D.unit := by
  symm
  apply ((F.restrict (𝟙 T) (Category.id_comp b)).principal F).unique _
    ((F.restrict (𝟙 T) (Category.id_comp b)).principal F).exists.choose_spec
  exact ⟨_, (F.act_unit F.anchor (fun g x h => F.anchor_restrict g x h)).trans
    F.restrict_id.symm⟩

#print axioms transition_comp
#print axioms transition_id
end
end Bridge434.Cech.Datum.Frame

