import ProjectiveEffective
import LiteralAssemble

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.Vojta Bridge434.Jac

namespace Q478.External

set_option synthInstance.maxSize 1000
set_option maxHeartbeats 3000000

abbrev VolumeInput := Coeff × EqProjective × ℕ × List (List Poly)

noncomputable def encodeVolume (c : VolumeInput) : ProjectiveInput :=
  (c.1, c.2.1, volumeHeight c.2.1.1 c.2.2.1 c.2.2.2)

theorem encodeVolume_computable : Computable encodeVolume := by
  have hl : Computable (fun c : VolumeInput => c.1) := Computable.fst
  have hq : Computable (fun c : VolumeInput => c.2.1) :=
    Computable.fst.comp Computable.snd
  have ht : Computable (fun c : VolumeInput => c.2.2) :=
    Computable.snd.comp Computable.snd
  exact hl.pair (hq.pair (volumeHeight_computable.comp ((Computable.fst.comp hq).pair ht)))

def VolumeInput.Valid {K : Type} [Field K] {X : Scheme.{0}} {π : X ⟶ sp K}
    (c : VolumeInput) (α : K) (e : ProjectiveEmbedding π) : Prop :=
  ∀ i : Fin e.n, patchIndex c.1 c.2.1 = i.val →
    ∃ (H : X.Line) (s : Fin e.n → X.Raw) (m : ℕ) (v : Fin m → X.Raw)
      (ps : List (Fin m → Poly)),
    c.2.2.2 = ps.map List.ofFn ∧ H.Generates s ∧
    (∀ {F : Type} [Field F] [Algebra K F] (y : X.pt F),
      π.pt y = Sp.pt (algebraMap K F) → y.support ∈ (e.patch i).U →
      e.Rep y (fun j => y.eval (s j))) ∧
    ∃ hp : (Geometry.canonical π * H ^ c.2.2.1).Generates v,
      (rawGenerator hp).Realizes (𝟙 X) (e.patch i) α (guardedRecipe (ps.map List.ofFn))

theorem volume_cut_effective :
    ∃ g : VolumeInput →. Poly, Partrec g ∧
      ∀ (K : Type) [Field K] [NumberField K] (X : Scheme.{0}) (π : X ⟶ sp K)
        [IsProper π] [Smooth π] [IsIntegral X],
      ∀ (H : X.Line), H.IsAmple → ∀ (m : ℕ), 0 < m →
      ∀ s : Γ(Geometry.Bridge.sheaf (Geometry.canonical π ^ m / H), ⊤), s ≠ 0 →
      ∀ (e : ProjectiveEmbedding π) (α : K) (c : VolumeInput),
      c.1.Represents α → c.2.1.Encodes α e → c.Valid α e →
      0 < topologicalKrullDim X →
        ∃ p ∈ g c, (∃ D : ℕ, ∀ t ∈ p, t.1.length = D) ∧
        ∃ Z : Set X, IsClosed Z ∧ Z ≠ Set.univ ∧
        (∀ y : sp K ⟶ X, y ≫ π = 𝟙 _ →
          supp (spMap (algebraMap K (AlgebraicClosure K)) ≫ y) ∈ Z) ∧
        ∀ {F : Type} [Field F] (x : X.pt F) (u : Fin e.n → F),
          e.HasCoordinates x u →
          (x.support ∈ Z ↔ p.eval ((π.pt x).toRingHom α) (List.ofFn u) = 0) := by
  obtain ⟨f, hf, h⟩ := projective_cut_effective
  refine ⟨fun c => f (encodeVolume c), hf.comp encodeVolume_computable, ?_⟩
  intro K _ _ X π _ _ _ H ha m hm s hs e α c hc hq hv hd
  refine h K X π H ha m hm s hs e α (encodeVolume c) hc hq ?_ hd
  intro i hi
  obtain ⟨B, t, n, v, ps, he, hg, hr, hp, hpos⟩ := hv i hi
  change ∃ p : Presentation (pb (𝟙 X) (FixedRank.logCanonicalBundle π (vanishing (X := X) ∅))),
    p.Realizes (𝟙 X) (e.patch i) α (volumeHeight c.2.1.1 c.2.2.1 c.2.2.2)
  rw [he, hq.1]
  exact volumeHeight_realizes c.2.2.1 hg hp i α ps hr hpos

#print axioms volume_cut_effective

end Q478.External
