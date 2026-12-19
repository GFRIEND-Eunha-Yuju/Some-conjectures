import WholeFiniteDescent

/-! # Proposition 4.2: spreading the whole complex cover

Use the tower of finitely generated subalgebras, not a tower of fields. Finiteness,
étaleness and surjectivity spread together. After that, extend a *single* model by
pullback; the map from the complex fibre need not cover a stage.
-/

open AlgebraicGeometry CategoryTheory Limits Filter
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Spread

namespace Positive.Whole
noncomputable section

namespace CoverSpread

section Tower
variable (R L : Type) [CommRing R] [CommRing L] [Algebra R L]

/-- Structure maps for OAI's finitely generated tower, including its given apex. -/
def base (i : WithTop (Finset L)) : (RingTower.fg R L).spec.obj i ⟶ Sp R :=
  WithTop.recTopCoe (Sp.map (algebraMap R L))
    (fun s ↦ Sp.map (algebraMap R (Algebra.adjoin R (s : Set L)))) i

theorem natural : (RingTower.fg R L).spec.Natural (Tower.const _ (Sp R)) (base R L) := by
  intro i j h
  change (RingTower.fg R L).spec.map h ≫ base R L i = base R L j ≫ 𝟙 _
  rw [Category.comp_id]
  induction i using WithTop.recTopCoe with
  | top => obtain rfl := WithTop.top_le_iff.mp h; rw [Tower.map_refl, Category.id_comp]
  | coe i => induction j using WithTop.recTopCoe <;> exact (Sp.map_comp ..).symm

end Tower

variable {R A B L : Type} [CommRing R] [CommRing A] [CommRing B] [CommRing L]
  [Algebra R A] [Algebra R B] [Algebra R L]
  {N₀ N NA NB : Scheme.{0}} {π : N₀ ⟶ Sp R} {ρ : N ⟶ Sp L} {t : N ⟶ N₀}
  {uA : NA ⟶ N₀} {πA : NA ⟶ Sp A} {aA : N ⟶ NA}
  {uB : NB ⟶ N₀} {πB : NB ⟶ Sp B} {aB : N ⟶ NB}

/-- Supply the comparison to any chosen pullback, preserving the given projection. -/
theorem comparison (j : A →ₐ[R] L) (sn : IsPullback t ρ π (Sp.map (algebraMap R L)))
    (sA : IsPullback uA πA π (Sp.map (algebraMap R A))) :
    ∃ a : N ⟶ NA, IsPullback a ρ πA (Sp.map j.toRingHom) ∧ a ≫ uA = t := by
  have e : Sp.map j.toRingHom ≫ Sp.map (algebraMap R A) = Sp.map (algebraMap R L) := by
    rw [← Sp.map_comp]
    exact congrArg Sp.map j.comp_algebraMap
  rw [← e] at sn
  exact ⟨_, sn.of_right' sA, sA.lift_fst ..⟩

/-- Compare prescribed models along any factorization `A → B → L`. Only the two
coordinates of each apex comparison are needed, not flatness or surjectivity. -/
theorem stage_factor (i : A →ₐ[R] B) (j : B →ₐ[R] L)
    (sA : IsPullback uA πA π (Sp.map (algebraMap R A)))
    (sB : IsPullback uB πB π (Sp.map (algebraMap R B)))
    (cA : aA ≫ πA = ρ ≫ Sp.map (j.comp i).toRingHom)
    (cB : aB ≫ πB = ρ ≫ Sp.map j.toRingHom) (e : aB ≫ uB = aA ≫ uA) :
    ∃ w : NB ⟶ NA, IsPullback w πB πA (Sp.map i.toRingHom) ∧ w ≫ uA = uB ∧ aB ≫ w = aA := by
  obtain ⟨w, sw, hw⟩ := comparison i sB sA
  refine ⟨w, sw, hw, sA.hom_ext ?_ ?_⟩
  · rw [Category.assoc, hw, e]
  · rw [Category.assoc, sw.w, ← Category.assoc, cB, Category.assoc, ← Sp.map_comp, cA]
    rfl

end CoverSpread

/-- Extend the same cover along an arbitrary factorization of its base comparison.
Both cover squares are cartesian, and the two comparisons compose to the original one. -/
theorem extend_spread_cover {N NA NB V VA : Scheme.{0}} {q : V ⟶ N} {qA : VA ⟶ NA}
    [IsFinite qA] [Etale qA] [Surjective qA] {bA : V ⟶ VA} {aA : N ⟶ NA}
    {aB : N ⟶ NB} {w : NB ⟶ NA} (sq : IsPullback bA q qA aA) (hw : aB ≫ w = aA) :
    ∃ (VB : Scheme.{0}) (qB : VB ⟶ NB) (v : VB ⟶ VA) (bB : V ⟶ VB),
      IsPullback v qB qA w ∧ IsPullback bB q qB aB ∧ bB ≫ v = bA ∧
      IsFinite qB ∧ Etale qB ∧ Surjective qB := by
  rw [← hw] at sq
  have sv := IsPullback.of_hasPullback qA w
  exact ⟨_, _, _, _, sv, sq.of_right' sv, sv.lift_fst ..,
    inferInstance, inferInstance, inferInstance⟩

variable {N₀ N V : Scheme.{0}} {π : N₀ ⟶ Sp qbar} [QuasiCompact π] [QuasiSeparated π]
  {t : N ⟶ N₀} {ρ : N ⟶ Sp ℂ}

/-- A whole finite étale surjection over the given complex fibre spreads to an actual
finitely generated `qbar`-subalgebra of `ℂ`. The first two squares concern the base;
the last one recovers the specified cover, including its map to that fibre. -/
theorem spread_complex_cover (sn : IsPullback t ρ π (Sp.map (algebraMap qbar ℂ)))
    (q : V ⟶ N) [IsFinite q] [Etale q] [Surjective q] :
    ∃ (A : Subalgebra qbar ℂ) (_ : A.FG) (NA : Scheme.{0}) (u : NA ⟶ N₀)
      (πA : NA ⟶ Sp A) (a : N ⟶ NA) (VA : Scheme.{0}) (qA : VA ⟶ NA) (b : V ⟶ VA),
      IsPullback u πA π (Sp.map (algebraMap qbar A)) ∧
      IsPullback a ρ πA (Sp.map A.val.toRingHom) ∧ a ≫ u = t ∧
      IsPullback b q qA a ∧ IsFinite qA ∧ Etale qA ∧ Surjective qA := by
  classical
  obtain ⟨s, hs⟩ := (spread_over_base (CoverSpread.natural qbar ℂ) sn q).exists
  exact ⟨Algebra.adjoin qbar (s : Set ℂ), ⟨s, rfl⟩, hs⟩

/-- The bound works for every larger subalgebra (not necessarily finitely generated)
and any chosen compatible model. If no comparison `aB` was specified, use
`CoverSpread.comparison B.val sn sB` to construct it. -/
theorem spread_complex_cover_to_models (sn : IsPullback t ρ π (Sp.map (algebraMap qbar ℂ)))
    (q : V ⟶ N) [IsFinite q] [Etale q] [Surjective q] :
    ∃ (A : Subalgebra qbar ℂ) (_ : A.FG), ∀ (B : Subalgebra qbar ℂ), A ≤ B →
      ∀ {NB : Scheme.{0}} {uB : NB ⟶ N₀} {πB : NB ⟶ Sp B} {aB : N ⟶ NB},
        IsPullback uB πB π (Sp.map (algebraMap qbar B)) →
        aB ≫ πB = ρ ≫ Sp.map B.val.toRingHom → aB ≫ uB = t →
        ∃ (VB : Scheme.{0}) (qB : VB ⟶ NB) (bB : V ⟶ VB),
          IsPullback bB q qB aB ∧ IsFinite qB ∧ Etale qB ∧ Surjective qB := by
  obtain ⟨A, hA, NA, u, πA, a, VA, qA, b, sA, cA, e, sq, hf, he, hs⟩ :=
    spread_complex_cover sn q
  refine ⟨A, hA, ?_⟩
  intro B h NB uB πB aB sB cB eB
  obtain ⟨w, _, _, hw⟩ := CoverSpread.stage_factor (Subalgebra.inclusion h) B.val
    sA sB cA.w cB (eB.trans e.symm)
  obtain ⟨VB, qB, _, bB, _, sb, _, hq⟩ := extend_spread_cover sq hw
  exact ⟨VB, qB, bB, sb, hq⟩

#print axioms CoverSpread.base
#print axioms CoverSpread.natural
#print axioms CoverSpread.comparison
#print axioms CoverSpread.stage_factor
#print axioms extend_spread_cover
#print axioms spread_complex_cover
#print axioms spread_complex_cover_to_models

end
end Positive.Whole
