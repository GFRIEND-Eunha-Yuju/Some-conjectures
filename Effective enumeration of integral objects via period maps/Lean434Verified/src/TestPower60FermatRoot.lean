import TestPower60FermatFinite

/-! Base change of the Fermat map along an arbitrary projective-space-valued
morphism. On the resulting cover a generating system has simultaneous roots,
with *one* line-bundle isomorphism working for every section. -/
noncomputable section
namespace Q478.Power60.Fermat
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits OAI.NumberTheory.Transcendence
open AlgebraicGeometry.PSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

variable {ι : Type} {n : ℕ} (hn : 0 < n) {T : Scheme.{0}} (f : T ⟶ PSpace ι)

include hn in
theorem baseChange [Finite ι] :
    IsFinite (pullback.fst f (power ι n)) ∧ Flat (pullback.fst f (power ι n)) ∧
      Surjective (pullback.fst f (power ι n)) := by
  obtain ⟨hf, hl, hs⟩ := finite_flat_surjective (ι := ι) hn
  exact ⟨inferInstance, inferInstance, inferInstance⟩

include hn in
theorem baseChange_preimage (i : ι) :
    pullback.fst f (power ι n) ⁻¹ᵁ (f ⁻¹ᵁ chart i) =
      pullback.snd f (power ι n) ⁻¹ᵁ chart i := by
  rw [← Scheme.Hom.comp_preimage, pullback.condition, Scheme.Hom.comp_preimage, preimage hn]

/-- The actual section on the inverse image of `f⁻¹ Uᵢ` is an n-th root of
    the pulled-back ratio, with no trivialisation or choice of scalar. -/
theorem baseChange_ratio (i j : ι) :
    (pullback.fst f (power ι n)).app (f ⁻¹ᵁ chart i) (f.app (chart i) (ratio i j)) =
      (pullback.snd f (power ι n)).appLE (chart i) _ (baseChange_preimage hn f i).le
        (ratio i j) ^ n := by
  let p := pullback.fst f (power ι n)
  let q := pullback.snd f (power ι n)
  have ha : f.app (chart i) ≫ p.app (f ⁻¹ᵁ chart i) =
      (power ι n).appLE (chart i) (chart i) (preimage hn i).ge ≫
        q.appLE (chart i) _ (baseChange_preimage hn f i).le := by
    rw [Scheme.Hom.app_eq_appLE f, Scheme.Hom.app_eq_appLE p,
      Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE]
    exact Scheme.Hom.appLE_congr_hom pullback.condition _
  have he := ConcreteCategory.congr_hom ha (ratio i j)
  simp only [CommRingCat.comp_apply, app_ratio hn, map_pow] at he
  exact he

include hn in
/-- A finite flat surjective cover giving simultaneous n-th roots, in the
OAI line-bundle model. Multiplication by the *same* `u` identifies the lines
and carries each pulled-back coordinate to the indicated power. -/
theorem exists_root_cover [Finite ι] {L : T.Line} {s : ι → T.Raw} (g : L.Generates s) :
    ∃ (Z : Scheme.{0}) (p : Z ⟶ T) (M : Z.Line) (t : ι → Z.Raw) (u : Z.Rawˣ),
      IsFinite p ∧ Flat p ∧ Surjective p ∧ M.Generates t ∧
        Z.principalLine u * p.lineMap L = M ^ n ∧
        ∀ i, u.val * p.rawMap (s i) = t i ^ n := by
  let Z := pullback g.hom (power ι n)
  let p : Z ⟶ T := pullback.fst g.hom (power ι n)
  let q : Z ⟶ PSpace ι := pullback.snd g.hom (power ι n)
  have eq : p ≫ g.hom = q ≫ power ι n := pullback.condition
  have hc : HasCoords (p ≫ g.hom) (fun i ↦ q.rawMap (X i) ^ n) := by
    rw [eq]
    simpa only [map_pow] using (coords ι n).comp q
  obtain ⟨u, hu⟩ := (g.hasCoords.comp p).exists_scale hc
  obtain ⟨hfin, hflat, hsurj⟩ := baseChange hn g.hom
  refine ⟨Z, p, q.lineMap (O1 ι), (fun i ↦ q.rawMap (X i)), u,
    hfin, hflat, hsurj, generates_pull_X q, ?_, hu⟩
  have hs := (g.pull p).scale u
  simp_rw [hu] at hs
  exact hs.unique ((generates_pull_X q).pow n).reg

#check finite_flat_surjective
#check exists_root_cover
#print axioms baseChange
#print axioms baseChange_preimage
#print axioms baseChange_ratio
#print axioms exists_root_cover
end Q478.Power60.Fermat
