import Q474.Geometry.GenericTransport
import OAI.NumberTheory.Vojta.Geometry.Birational.IsomorphismLocus
import OAI.NumberTheory.Vojta.Geometry.LineBundle.SectionOperations
import OAI.NumberTheory.Vojta.Geometry.Scheme.FunctionField

/-! Transport of the interior torus coordinates to a birational model. -/

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Vojta.Geometry

namespace Q474.Geometry

variable {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y]
  {K : Type} [Field K] {κ : Type}

/-- On the common dense open both maps of stalks are bijective. At the
generic point this gives surjectivity of the pullback of rational functions. -/
theorem birat_mapFn_surjective (p : Y ⟶ X) [IsDominant p] (hb : Birat p) :
    Function.Surjective p.mapFn := by
  obtain ⟨W, i, hi, hd, hj, _⟩ := hb
  obtain ⟨y, hy⟩ := (show Dense (Set.range i) from i.denseRange).nonempty
  have hg : genericPoint Y ∈ Set.range i :=
    (genericPoint_specializes y).mem_open i.isOpenMap.isOpen_range hy
  have hs : Function.Surjective (p.mapOs (genericPoint Y)) := by
    obtain ⟨w, hw⟩ := hg
    rw [← hw]
    intro a
    obtain ⟨b, h⟩ := ((i ≫ p).bijective_mapOs w).surjective (i.mapOs w a)
    refine ⟨b, (i.bijective_mapOs w).injective ?_⟩
    rw [i.comp_mapOs] at h
    exact h
  intro f
  obtain ⟨a, ha⟩ := hs f
  refine ⟨X.toFn _ a, ?_⟩
  rw [p.mapFn_toFn, Y.toFn_genericPoint]
  exact ha

/-- The pullbacks are regular units on the whole inverse image of the
interior, including exceptional fibres there. They generate the new
function field and satisfy precisely the original Laurent equations. -/
theorem biratCoordinates [Fintype κ] (π : X ⟶ Sp K) (p : Y ⟶ X) (hb : Birat p)
    {T : Set X} (f : κ → X.Raw) (hf : ∀ i, X.RegOn T (f i))
    (hu : ∀ i x, x ∈ T → IsUnit (f i x)) :
    letI := π.spFn.toAlgebra
    letI := (p ≫ π).spFn.toAlgebra
    IntermediateField.adjoin K (Set.range fun i => X.atGen (f i)) = ⊤ →
      (∀ i, Y.RegOn (p ⁻¹' T) (p.rawMap (f i))) ∧
      (∀ i y, y ∈ p ⁻¹' T → IsUnit (p.rawMap (f i) y)) ∧
      IntermediateField.adjoin K (Set.range fun i => Y.atGen (p.rawMap (f i))) = ⊤ ∧
      genericEquations K (fun i => Y.atGen (p.rawMap (f i))) =
        genericEquations K (fun i => X.atGen (f i)) := by
  let _ := π.spFn.toAlgebra
  let _ := (p ≫ π).spFn.toAlgebra
  intro hgen
  have := hb.isDominant
  let σ : X.Fn →ₐ[K] Y.Fn :=
    { p.mapFn with commutes' := fun a => (p.spFn_comp π a).symm }
  have eq : (fun i => Y.atGen (p.rawMap (f i))) = σ ∘ (fun i => X.atGen (f i)) :=
    funext fun i => p.atGen_rawMap (f i)
  refine ⟨fun i y hy => (hf i (p y) hy).map p y,
    fun i y hy => (hu i (p y) hy).map (p.mapOs y), ?_, ?_⟩
  · rw [eq]
    let E := IntermediateField.adjoin K (Set.range (σ ∘ (fun i => X.atGen (f i))))
    have hle : IntermediateField.adjoin K (Set.range fun i => X.atGen (f i)) ≤ E.comap σ := by
      apply IntermediateField.adjoin_le_iff.mpr
      rintro _ ⟨i, rfl⟩
      exact IntermediateField.subset_adjoin K _ ⟨i, rfl⟩
    rw [hgen] at hle
    apply top_unique
    intro a _
    obtain ⟨b, rfl⟩ := birat_mapFn_surjective p hb a
    exact hle (show b ∈ (⊤ : IntermediateField K X.Fn) from trivial)
  · rw [eq]
    exact genericEquations_algHom σ _

end Q474.Geometry
