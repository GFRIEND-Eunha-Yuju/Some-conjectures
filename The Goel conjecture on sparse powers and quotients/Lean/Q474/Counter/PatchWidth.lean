import Q474.Counter.PatchCodes
import Q474.Counter.PatchBoundary

open Q474.Decision Q474.Decision.FieldCode
open OAI.NumberTheory.Transcendence.Effective OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta
open scoped NumberField Classical
namespace Q474.Counter

theorem can_patch_width :
    Can (INPUT u : GraphFamily × ℕ, ALL _ : ∃ W, familyWidth u = Part.some W,
      FIND W, familyWidth u = Part.some W) := by
  apply can_iff_partrec.mpr
  refine ⟨familyWidth,familyWidth_partrec,?_⟩
  rintro u ⟨W,hW⟩
  exact ⟨W,Part.eq_some_iff.mp hW,hW⟩

def PatchWidth {K α : Type} [Field K] (g : α → K) (P W : ℕ) : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (e : K ≃+* L),
    ∃ T : Finset (FinPlace L),
      (∑ v ∈ T, primeWeight v) + normalizedLogDiscriminant L ≤ W ∧
      (∀ v : FinPlace L, v.resPrime.val ∣ P → v ∈ T) ∧
      ∀ v : FinPlace L, v ∉ T → ∀ j, v.abv (e (g j)) = 1

theorem effective_patch_width :
    Can (ALL (α K : Type) [Fintype α] [Field K] [NumberField K] [ERep α] [ERep K],
      finData α ⟶ₑ enumField K ⟶ₑ
      INPUT (a : K) (rel : List Rational.Code) (g : α → K) (P : ℕ),
      ALL (_ : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤)
        (_ : IsIntegral ℤ a) (_ : Rational.Relation a rel) (_ : ∀ i, g i ≠ 0) (_ : 0 < P),
      FIND W : ℕ, PatchWidth g P W) := by
  eff_intro' α K +fd a rel g P hgen ha hr hg hP
  eff_obtain l hl := fd eff_snd
  eff_obtain ps hps := effective_patch_codes K a rel (l.map g) hgen hr
  · eff
  · eff
  · eff
  · eff
  obtain ⟨W,hW,_⟩ := familyWidth_correct hgen ha hr hps (RingEquiv.refl K) P hP
  eff_obtain b hb := can_patch_width ((rel,ps),P) ⟨W,hW⟩
  · eff
  eff_use b
  · eff
  intro L _ _ e
  obtain ⟨w,hw,T,ht,hT,hu⟩ := familyWidth_correct hgen ha hr hps e P hP
  have he : b = w := Part.some_inj.mp (hb.symm.trans hw)
  subst b
  refine ⟨T,ht,hT,?_⟩
  intro v hv j
  exact (hu v hv _ (List.mem_map.mpr ⟨j,hl j,rfl⟩)).2 (hg j)

end Q474.Counter
