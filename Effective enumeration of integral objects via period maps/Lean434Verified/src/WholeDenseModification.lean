import WholeSupport
import WholeDisjoint
import WholeBaseOpen
import WholeExtendEtale

/-! # Restoring the dense isomorphism locus without changing the chart

The base is reduced, not necessarily irreducible.  Restrict the given modification
by base change to the closure of the open, then adjoin its closed complement.
The two supports need not be disjoint: the common frontier is precisely what
we can omit when asserting a dense isomorphism locus.  Complete the étale map
with a section only after pulling back the original chart.
-/

open AlgebraicGeometry CategoryTheory Limits
namespace Positive.Whole

universe u
variable {X V N Z : Scheme.{u}}

/-- On a reduced base any such open chart factors through the same kind of diagram
with dense isomorphism locus and surjective finite étale cover. The composite to
`Z` is unchanged on the *entire* original chart. -/
theorem dense_modification [AlgebraicGeometry.IsReduced Z]
    (p : N ⟶ Z) [IsFinite p] (O : Z.Opens) [IsIso (p ∣_ O)]
    (q : V ⟶ N) [IsFinite q] [Etale q] (j : X ⟶ V) [IsOpenImmersion j]
    (hr : Set.range (j ≫ q ≫ p) ⊆ (O : Set Z)) :
    ∃ (N' : Scheme.{u}) (p' : N' ⟶ Z) (_ : IsFinite p') (U : Z.Opens) (_ : Dense (U : Set Z))
      (_ : IsIso (p' ∣_ U)) (V' : Scheme.{u}) (q' : V' ⟶ N') (_ : IsFinite q')
      (_ : Etale q') (_ : Surjective q') (j' : X ⟶ V') (_ : IsOpenImmersion j'),
      Set.range (j' ≫ q' ≫ p') ⊆ (U : Set Z) ∧ j' ≫ q' ≫ p' = j ≫ q ≫ p := by
  obtain ⟨C, C', i, i', hi, hi', ri, ri', iso, iso', _, _, hd⟩ := exists_support_pair O
  let f := pullback.fst p i ≫ p
  have hf : IsIso (f ∣_ O) := isIso_pullback_comp_restrict i O p
  have hleft : Disjoint (Set.range f) (outsideClosure O : Set Z) := by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨x, rfl⟩ hx
    apply hx
    rw [← ri]
    exact ⟨pullback.snd p i x, by rw [← Scheme.Hom.comp_apply, ← pullback.condition]⟩
  have hright : Disjoint (Set.range i') (O : Set Z) := by
    rw [ri']; exact disjoint_compl_left
  have hiso := isIso_coprod_desc_restrict_sup f i' O (outsideClosure O) hleft hright
  obtain ⟨l, hl, el⟩ := exists_openImmersion_pullback_fst i O p q j hr
  obtain ⟨V', q', hq', he', hs', v, hv, ev⟩ :=
    extend_finite_etale (pullback.snd q (pullback.fst p i)) C'
  have eq : (l ≫ v) ≫ q' ≫ coprod.desc f i' = j ≫ q ≫ p := by
    rw [Category.assoc, ← Category.assoc v, ev, Category.assoc, coprod.inl_desc]
    unfold f
    rw [← Category.assoc (pullback.snd _ _), ← pullback.condition, ← Category.assoc, ← Category.assoc, el,
      Category.assoc]
  refine ⟨_, coprod.desc f i', by unfold f; infer_instance, _, hd, hiso, V', q', hq', he', hs',
    l ≫ v, by infer_instance, ?_, eq⟩
  rw [eq]
  exact hr.trans (show (O : Set Z) ⊆ ((O ⊔ outsideClosure O : Z.Opens) : Set Z) from le_sup_left)

#print axioms dense_modification
end Positive.Whole
