import GaloisMatchCocycle

open AlgebraicGeometry CategoryTheory
namespace Bridge434.Cech.Datum.Frame
noncomputable section

set_option maxHeartbeats 2800000
set_option synthInstance.maxSize 1600
set_option backward.isDefEq.respectTransparency false

variable {S A T : Scheme.{0}} {D : Atlas S} [GroupoidLaws D]
  {a : A ⟶ S} [Etale a] [Surjective a] {d : Datum D a}
  {c : T ⟶ S}

private theorem gauge_actions (F G H : d.Frame c) (r s : T ⟶ D.R)
    (hr : ∃ h : F.CanAct r, F.act r h = G)
    (hs : ∃ h : G.CanAct s, G.act s h = H)
    (e : s ≫ D.t = r ≫ D.s) :
    ∃ h : F.CanAct (D.join s r e), F.act (D.join s r e) h = H := by
  obtain ⟨h, rfl⟩ := hr
  obtain ⟨j, rfl⟩ := hs
  exact ⟨_, (F.act_comp r s h e).symm⟩

theorem transition_gauge (F G : d.Frame c) (h : T ⟶ D.R)
    (hh : G.CanAct h) (he : G.act h hh = F)
    (k : T ⟶ T) (hk : k ≫ c = c) :
    D.join (k ≫ h) (G.transition k hk)
      (by rw [Category.assoc, (G.canAct_iff h).mp hh, G.transition_s]) =
    D.join (F.transition k hk) h
      (by rw [F.transition_t, ← G.anchor_act h hh, he]) := by
  apply ((F.restrict k hk).principal G).unique
  · refine gauge_actions G (G.restrict k hk) _ _ _ (G.transition_spec k hk) ?_ _
    have hp := congrArg (fun H : d.Frame c => H.restrict k hk) he
    rw [G.restrict_act] at hp
    exact ⟨by rw [canAct_iff, Category.assoc, (G.canAct_iff h).mp hh, G.anchor_pull], hp⟩
  · exact gauge_actions G F _ _ _ ⟨hh, he⟩ (F.transition_spec k hk) _

variable {K M : Type} [Field K] [Field M] [Algebra K M]
  {b : Spec (CommRingCat.of K) ⟶ S}
  (F G : d.Frame (Spec.map (CommRingCat.ofHom (algebraMap K M)) ≫ b))

def GaloisGauge (h : Spec (CommRingCat.of M) ⟶ D.R)
    (hs : h ≫ D.s = F.anchor) (ht : h ≫ D.t = G.anchor) : Prop :=
  ∀ σ : M ≃ₐ[K] M,
    D.join (Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ h) (G.galoisArrow σ)
      (by rw [Category.assoc, ht, G.galoisArrow_s]) =
    D.join (F.galoisArrow σ) h (by rw [F.galoisArrow_t, hs])

theorem gauge_of_change (h : Spec (CommRingCat.of M) ⟶ D.R)
    (hh : G.CanAct h) (he : G.act h hh = F) :
    F.GaloisGauge G h (by rw [← G.anchor_act h hh, he]) ((G.canAct_iff h).mp hh) := by
  intro σ
  exact transition_gauge F G h hh he _ (galois_over (b := b) σ)

theorem exists_galoisGauge :
    ∃ h : Spec (CommRingCat.of M) ⟶ D.R, ∃ hs : h ≫ D.s = F.anchor,
      ∃ ht : h ≫ D.t = G.anchor, F.GaloisGauge G h hs ht := by
  obtain ⟨h, ⟨hh, he⟩, _⟩ := F.principal G
  exact ⟨h, by rw [← G.anchor_act h hh, he], (G.canAct_iff h).mp hh,
    F.gauge_of_change G h hh he⟩

#print axioms exists_galoisGauge
end
end Bridge434.Cech.Datum.Frame
