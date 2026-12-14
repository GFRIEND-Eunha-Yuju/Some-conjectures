import Q474.Geometry.TorusUniversal
import OAI.NumberTheory.Transcendence.Geo.Proj.Tautological

/-! The split torus as the common unit locus in relative projective space.
We construct the inverse on that locus from ratios of the tautological
sections. No hypothesis on the image of the map is needed. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits AddMonoidAlgebra
open OAI.NumberTheory.Transcendence LineBundle
namespace Q474.Geometry

variable {K α : Type} [Field K] [Fintype α] {W : Scheme.{0}}
local notation "T" => Sp (AddMonoidAlgebra K (α → ℤ))
local notation "P" => Sp K ⨯ PSpace (Option α)

theorem stratumUnits_pull (a : W ⟶ T) (i : α) :
    a.rawMap (stratumUnits (𝟙 T) i).val = (stratumUnits a i).val := by
  change a.rawMap (Scheme.Hom.spCoord (𝟙 T) (single (Pi.basisFun ℤ α i) 1)) = _
  rw [← Scheme.Hom.comp_spCoord, Category.comp_id]
  rfl

private theorem torus_embedding_mono (e : T ⟶ P)
    (hπ : e ≫ prod.fst = Sp.map singleZeroRingHom)
    (hφ : PSpace.HasCoords (e ≫ prod.snd)
      (fun j : Option α => j.elim 1 (fun i => (stratumUnits (𝟙 T) i).val))) :
    Mono e := by
  constructor
  intro W a b hab
  apply torus_hom_ext
  · rw [← hπ, ← Category.assoc, ← Category.assoc, hab]
  intro i
  have he : a ≫ e ≫ prod.snd = b ≫ e ≫ prod.snd := by
    rw [← Category.assoc, ← Category.assoc, hab]
  have h := ((hφ.comp a).eq_iff_cross (hφ.comp b)).mp he (some i) none
  change a.rawMap (stratumUnits (𝟙 T) i).val * b.rawMap 1 =
    a.rawMap 1 * b.rawMap (stratumUnits (𝟙 T) i).val at h
  rwa [map_one, map_one, mul_one, one_mul, stratumUnits_pull, stratumUnits_pull] at h

private theorem torus_embedding_lift (e : T ⟶ P)
    (hπ : e ≫ prod.fst = Sp.map singleZeroRingHom)
    (hφ : PSpace.HasCoords (e ≫ prod.snd)
      (fun j : Option α => j.elim 1 (fun i => (stratumUnits (𝟙 T) i).val)))
    (a : W ⟶ P) (hu : ∀ j, IsUnit (a.rawMap (PSpace.relX (Sp K) j))) :
    ∃ b : W ⟶ T, b ≫ e = a := by
  let w := fun j => (hu j).unit
  let f := fun i : α => (w none)⁻¹ * w (some i)
  have ha : PSpace.HasCoords (a ≫ prod.snd) (fun j => (w j).val) :=
    (PSpace.hasCoords_relX (Sp K)).comp a
  have hf : ∀ i x, W.RegAt x (f i).val := by
    intro i x
    have h : ha.line.RegAt x (w none).val := ha.generates.reg none x
    exact W.regAt_𝒪.mp (h.frame_iff.mp (ha.generates.reg (some i) x))
  obtain ⟨b, hb, hb'⟩ := torus_lift (a ≫ prod.fst) f hf
  refine ⟨b, prod.hom_ext ?_ ?_⟩
  · rw [Category.assoc, hπ, hb]
  rw [Category.assoc]
  apply ((hφ.comp b).eq_iff ha).mpr
  refine ⟨w none, ?_⟩
  rintro (_ | i)
  · change (w none).val * b.rawMap 1 = _
    rw [map_one, mul_one]
  · change (w none).val * b.rawMap (stratumUnits (𝟙 T) i).val = (w (some i)).val
    rw [stratumUnits_pull, hb', show (f i).val =
      ((w none)⁻¹).val * (w (some i)).val from rfl, Units.mul_inv_cancel_left]

set_option maxHeartbeats 2200000 in
theorem torus_open :
    ∃ e : T ⟶ P, IsOpenImmersion e ∧
      e ≫ prod.fst = Sp.map singleZeroRingHom ∧
      PSpace.HasCoords (e ≫ prod.snd)
        (fun j : Option α => j.elim 1 (fun i => (stratumUnits (𝟙 T) i).val)) ∧
      ∀ x : ↥(P), x ∈ Set.range e ↔ ∀ i, IsUnit (PSpace.relX (Sp K) i x) := by
  let s := fun j : Option α => j.elim (1 : (T).Raw) (fun i => (stratumUnits (𝟙 T) i).val)
  have hs : (1 : (T).Line).Generates s := by
    constructor
    · rintro (_ | i)
      · exact reg_one _
      · exact fun x => (T).regAt_𝒪.mpr (stratumUnits_regular (𝟙 T) i x)
    · exact fun x => ⟨none, isUnit_one⟩
  let e : T ⟶ P := prod.lift (Sp.map singleZeroRingHom) hs.hom
  have hπ : e ≫ prod.fst = Sp.map singleZeroRingHom := prod.lift_fst .. 
  have hφ : PSpace.HasCoords (e ≫ prod.snd) s := by
    unfold e
    rw [prod.lift_snd]
    exact hs.hasCoords
  have := torus_embedding_mono e hπ hφ
  let U : (P).Opens := ⟨⋂ i : Option α, (PSpace.relChart (Sp K) i : Set ↥(P)),
    isOpen_iInter_of_finite (fun i => (PSpace.relChart (Sp K) i).isOpen)⟩
  have hmem (x : ↥(P)) : x ∈ U ↔ ∀ i, IsUnit (PSpace.relX (Sp K) i x) := by
    simp only [PSpace.isUnit_relX]
    exact Set.mem_iInter
  have hi : Set.range e ⊆ Set.range U.ι := by
    rw [U.range_ι]
    rintro _ ⟨x, rfl⟩
    apply Set.mem_iInter.mpr
    intro j
    change (e ≫ prod.snd) x ∈ PSpace.chart j
    apply (hφ.mem_chart j x).mpr
    cases j with
    | none => exact isUnit_one
    | some i => exact Pi.isUnit_iff.mp (stratumUnits (𝟙 T) i).isUnit x
  obtain ⟨b, hb⟩ := torus_embedding_lift e hπ hφ U.ι (by
    intro i
    apply Pi.isUnit_iff.mpr
    intro x
    exact ((hmem x.val).mp x.property i).map (U.ι.mapOs x))
  let a := IsOpenImmersion.lift U.ι e hi
  have ha : a ≫ U.ι = e := IsOpenImmersion.lift_fac .. 
  have ha' : IsIso a := by
    refine ⟨b, (cancel_mono e).mp ?_, (cancel_mono U.ι).mp ?_⟩
    · rw [Category.assoc, hb, ha, Category.id_comp]
    · rw [Category.assoc, ha, hb, Category.id_comp]
  refine ⟨e, ?_, hπ, hφ, ?_⟩
  · rw [← ha]
    infer_instance
  · intro x
    rw [← hmem]
    constructor
    · exact fun hx => U.range_ι.le (hi hx)
    · intro hx
      exact ⟨b ⟨x, hx⟩, show (b ≫ e) ⟨x, hx⟩ = x by rw [hb]; rfl⟩

end Q474.Geometry
