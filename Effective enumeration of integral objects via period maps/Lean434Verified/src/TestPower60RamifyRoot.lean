import TestPower60RamifyProjective
import TestPower60FermatRoot

/-! The same Fermat pullback realizes the common line root and all SNC labels.
The unlabelled existential `Fermat.exists_root_cover` forgets its second
projection, so we keep the square throughout the common-scale construction. -/
noncomputable section
namespace Q478.Power60.Ramify
open AlgebraicGeometry CategoryTheory Limits Scheme OAI.NumberTheory.Transcendence
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable {X Y : Scheme.{0}} {α : Type} {ι : Type*} {m : ℕ} {L : X.Line} {s : α → X.Raw}
    {f : X ⟶ base} {J : α → X.IdealSheafData} {D : ι → X.IdealSheafData}
    {p : Y ⟶ X} {q : Y ⟶ PSpace α}

/-- One scale identifies both the lines and every coordinate on a specified square. -/
theorem root_scale (g : L.Generates s) (sq : IsPullback p q g.hom (Fermat.power α m)) :
    ∃ u : Y.Rawˣ, Y.principalLine u * p.lineMap L = (q.lineMap (PSpace.O1 α)) ^ m ∧
      ∀ i, u.val * p.rawMap (s i) = q.rawMap (PSpace.X i) ^ m := by
  have hc : PSpace.HasCoords (p ≫ g.hom) (fun i ↦ q.rawMap (PSpace.X i) ^ m) := by
    rw [sq.w]
    simpa only [map_pow] using (Fermat.coords α m).comp q
  obtain ⟨u, hu⟩ := (g.hasCoords.comp p).exists_scale hc
  refine ⟨u, ?_, hu⟩
  have hs := (g.pull p).scale u
  simp_rw [hu] at hs
  exact hs.unique ((PSpace.generates_pull_X q).pow m).reg

/-- All data on the actual categorical pullback, with no choice of the
upstairs generating system: it is the pullback of the tautological one. -/
theorem root_pullback [Finite α] (hm : 0 < m) (g : L.Generates s)
    (h : f.SNC (Sum.elim J D)) (hJ : ∀ i x, (J i).stalk x = Ideal.span {s i x}) :
    let Z := pullback g.hom (Fermat.power α m)
    let p : Z ⟶ X := pullback.fst g.hom (Fermat.power α m)
    let q : Z ⟶ PSpace α := pullback.snd g.hom (Fermat.power α m)
    let M := q.lineMap (PSpace.O1 α)
    let t := fun i ↦ q.rawMap (PSpace.X i)
    IsFinite p ∧ Flat p ∧ Surjective p ∧ M.Generates t ∧
      (∃ u : Z.Rawˣ, Z.principalLine u * p.lineMap L = M ^ m ∧
        ∀ i, u.val * p.rawMap (s i) = t i ^ m) ∧
      (∀ i z, (hyperplane q i).stalk z = Ideal.span {t i z}) ∧
      Smooth (p ≫ f) ∧ (p ≫ f).SNC (Sum.elim (hyperplane q) (fun k ↦ (D k).comap p)) ∧
      ∀ i, (J i).comap p = (hyperplane q i) ^ m := by
  have sq := IsPullback.of_hasPullback g.hom (Fermat.power α m)
  obtain ⟨hf, hl, hs⟩ := Fermat.baseChange hm g.hom
  obtain ⟨mult, sm, snc⟩ := projective hm g.hasCoords hJ h sq
  exact ⟨hf, hl, hs, PSpace.generates_pull_X _, root_scale g sq,
    stalk_hyperplane _, sm, snc, mult⟩

/-- Existential form retaining the Cartesian square and the zero ideals of `t`.
The same unit `u` works for every label. -/
theorem exists_root_cover [Finite α] (hm : 0 < m) (g : L.Generates s)
    (h : f.SNC (Sum.elim J D)) (hJ : ∀ i x, (J i).stalk x = Ideal.span {s i x}) :
    ∃ (Z : Scheme.{0}) (p : Z ⟶ X) (q : Z ⟶ PSpace α) (M : Z.Line)
      (t : α → Z.Raw) (u : Z.Rawˣ) (E : α → Z.IdealSheafData),
      IsPullback p q g.hom (Fermat.power α m) ∧ IsFinite p ∧ Flat p ∧ Surjective p ∧
      M.Generates t ∧ PSpace.HasCoords q t ∧ Z.principalLine u * p.lineMap L = M ^ m ∧
      (∀ i, u.val * p.rawMap (s i) = t i ^ m) ∧
      (∀ i z, (E i).stalk z = Ideal.span {t i z}) ∧
      Smooth (p ≫ f) ∧ (p ≫ f).SNC (Sum.elim E (fun k ↦ (D k).comap p)) ∧
      ∀ i, (J i).comap p = (E i) ^ m := by
  let q := pullback.snd g.hom (Fermat.power α m)
  obtain ⟨hf, hl, hs, ht, ⟨u, hL, hu⟩, he, sm, snc, mult⟩ := root_pullback hm g h hJ
  exact ⟨_, _, q, _, _, u, hyperplane q, IsPullback.of_hasPullback _ _, hf, hl, hs,
    ht, PSpace.hasCoords_pull_X q, hL, hu, he, sm, snc, mult⟩

#check root_pullback
#check exists_root_cover
#print axioms root_scale
#print axioms root_pullback
#print axioms exists_root_cover
end Q478.Power60.Ramify
