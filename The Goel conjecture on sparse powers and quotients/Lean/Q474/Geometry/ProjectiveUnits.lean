import Q474.Geometry.ProjectiveGeneration
import OAI.NumberTheory.Vojta.Geometry.Scheme.Image
import OAI.NumberTheory.Vojta.Geometry.LineBundle.SectionOperations
import OAI.NumberTheory.Transcendence.Geo.Proj.Projective
import Mathlib.AlgebraicGeometry.Noetherian

/-! The projective closure of the image of a tuple of invertible regular
functions. On the open where all homogeneous coordinates are invertible
the ratios are units, and their pullbacks are exactly the given functions. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open OAI.NumberTheory.Transcendence LineBundle
open OAI.NumberTheory.Vojta.Geometry

namespace Q474.Geometry

variable {K κ : Type} [Field K] {W X : Scheme.{0}} [IsIntegral W] [IsIntegral X]

private theorem regular_unit_ratio {L : X.Line} {s t : X.Raw}
    (hs : L.Reg s) (ht : L.Reg t) (x : X) (hu : IsUnit (s x)) (hv : IsUnit (t x)) :
    let g := (1 : X.Line).extendFn (X.atGen s / X.atGen t)
    X.RegAt x g ∧ IsUnit (g x) := by
  intro g
  have hr : (1 : X.Line).Regular x (X.atGen s / X.atGen t) := by
    simpa only [div_eq_mul_inv, mul_inv_cancel] using
      (hs x).regular.mul ((ht x).regular_inv hv)
  refine ⟨X.regAt_𝒪.mp hr.regAt_extendFn, ?_⟩
  have he : g x * t x = s x := by
    apply X.toFn_injective x
    rw [map_mul, (ht x).toFn, (hs x).toFn]
    have hg : X.toFn x (g x) = _ := hr.toFn_extendFn
    rw [hg, coeff_one, one_mul, mul_left_comm, div_mul_cancel₀ _ ((ht x).atGen_ne_zero hv)]
  exact (IsUnit.mul_iff.mp (he.symm ▸ hu)).1

omit [IsIntegral W] in
theorem reg_generators_unit [Finite κ] (φ : X ⟶ PSpace (Option κ))
    (T : X.Opens)
    (hT : ∀ i x, x ∈ T → IsUnit (φ.rawMap (PSpace.X i) x)) :
    let f := fun i : κ => (1 : X.Line).extendFn
      (X.atGen (φ.rawMap (PSpace.X (some i))) / X.atGen (φ.rawMap (PSpace.X none)))
    (∀ i, X.RegOn T (f i)) ∧ (∀ i x, x ∈ T → IsUnit (f i x)) := by
  intro f
  have g := PSpace.generates_pull_X φ
  have h (i : κ) (x : X) (hx : x ∈ T) :=
    regular_unit_ratio (g.reg (some i)) (g.reg none) x (hT _ x hx) (hT _ x hx)
  exact ⟨fun i x hx => (h i x hx).1, fun i x hx => (h i x hx).2⟩

set_option maxHeartbeats 2500000 in
theorem projective_unit_model [NoetherianSpace W] [Finite κ]
    (ρ : W ⟶ Sp K) (t : κ → W.Raw)
    (ht : ∀ i x, W.RegAt x (t i)) (hu : ∀ i x, IsUnit (t i x)) :
    ∃ (X : Scheme.{0}) (π : X ⟶ Sp K) (q : W ⟶ X) (φ : X ⟶ PSpace (Option κ))
      (T : X.Opens) (f : κ → X.Raw) (_ : IsIntegral X),
      IsProjective π ∧ IsClosedImmersion (prod.lift π φ) ∧
      IsDominant q ∧ q ≫ π = ρ ∧ Set.range q ⊆ (T : Set X) ∧
      PSpace.HasCoords (q ≫ φ) (fun i => i.elim 1 t) ∧
      (∀ x, x ∈ T ↔ ∀ i, IsUnit (φ.rawMap (PSpace.X i) x)) ∧
      (∀ i, X.RegOn T (f i)) ∧ (∀ i x, x ∈ T → IsUnit (f i x)) ∧
      (∀ i, q.rawMap (f i) = t i) ∧
      (letI := π.spFn.toAlgebra
       IntermediateField.adjoin K (Set.range fun i => X.atGen (f i)) = ⊤) := by
  let a : Option κ → W.Raw := fun i => i.elim 1 t
  have ha : (1 : W.Line).Generates a := by
    constructor
    · rintro (_ | i)
      · exact reg_one _
      · exact fun x => W.regAt_𝒪.mpr (ht i x)
    · intro x
      exact ⟨none, isUnit_one⟩
  let r := prod.lift ρ ha.hom
  let q := r.toImage
  let π := r.imageι ≫ prod.fst
  let φ := r.imageι ≫ prod.snd
  have := isIntegral_image r
  have hm : IsClosedImmersion (prod.lift π φ) := by
    have he : prod.lift π φ = r.imageι := by
      apply prod.hom_ext <;> simp [π, φ]
    rw [he]
    infer_instance
  have hq : IsDominant q := by unfold q; infer_instance
  have hπ : q ≫ π = ρ := by
    unfold q π
    rw [← Category.assoc, r.toImage_imageι]
    exact prod.lift_fst .. 
  have hφ : PSpace.HasCoords (q ≫ φ) a := by
    unfold q φ
    rw [← Category.assoc, r.toImage_imageι, show r ≫ prod.snd = ha.hom from prod.lift_snd ..]
    exact ha.hasCoords
  let s := fun i => φ.rawMap (PSpace.X i)
  let T : r.image.Opens := ⟨⋂ i, (r.image.unitOpen (s i) : Set r.image),
    isOpen_iInter_of_finite (fun i => (r.image.unitOpen (s i)).isOpen)⟩
  have hs := PSpace.generates_pull_X φ
  have hT (i) (x : r.image) (hx : x ∈ T) : IsUnit (s i x) :=
    (hs.reg i).mem_unitOpen.mp (Set.mem_iInter.mp hx i)
  have eq (i) : hφ.unit.val * q.rawMap (s i) = a i := by
    have h := hφ.unit_mul i
    rw [Scheme.Hom.comp_rawMap, RingHom.comp_apply] at h
    exact h
  have ht' : Set.range q ⊆ (T : Set r.image) := by
    rintro _ ⟨w, rfl⟩
    apply Set.mem_iInter.mpr
    intro i
    apply (hs.reg i).mem_unitOpen.mpr
    have ha' : IsUnit (a i w) := by
      cases i with
      | none => exact isUnit_one
      | some j => exact hu j w
    rw [← eq i, Pi.mul_apply, q.rawMap_apply] at ha'
    exact (isUnit_map_iff (q.mapOs w) _).mp (IsUnit.mul_iff.mp ha').2
  let f := fun i : κ => (1 : r.image.Line).extendFn
    (r.image.atGen (s (some i)) / r.image.atGen (s none))
  obtain ⟨hf, hf'⟩ := reg_generators_unit φ T hT
  have h0 : r.image.atGen (s none) ≠ 0 := by
    apply (hs.reg none (q (genericPoint W))).atGen_ne_zero
    exact hT none _ (ht' (Set.mem_range_self _))
  refine ⟨_, π, q, φ, T, f, inferInstance, ?_, hm, hq, hπ, ht', hφ, ?_, hf, hf', ?_, ?_⟩
  · unfold π
    have := IsProjective.of_isClosedImmersion r.imageι
    infer_instance
  · intro x
    exact ⟨fun hx i => hT i x hx, fun h => Set.mem_iInter.mpr fun i =>
      (hs.reg i).mem_unitOpen.mpr (h i)⟩
  · intro i
    have hqf : (1 : W.Line).Reg (q.rawMap (f i)) :=
      fun w => W.regAt_𝒪.mpr ((hf i _ (ht' (Set.mem_range_self w))).map q w)
    apply hqf.eq_of_atGen_eq (fun w => W.regAt_𝒪.mpr (ht i w))
    rw [q.atGen_rawMap, atGen_extendFn, map_div₀, ← q.atGen_rawMap, ← q.atGen_rawMap]
    have e₁ := congrArg W.atGen (eq (some i))
    have e₀ := congrArg W.atGen (eq none)
    change W.atGen (_ * _) = W.atGen (1 : W.Raw) at e₀
    rw [map_mul, map_one] at e₀
    rw [map_mul] at e₁
    refine (div_eq_iff ?_).mpr ?_
    · intro hz
      rw [hz, mul_zero] at e₀
      exact zero_ne_one e₀
    · change _ = W.atGen (a (some i)) * _
      rw [← e₁, mul_right_comm, e₀, one_mul]
  · let _ := π.spFn.toAlgebra
    have hg := projective_chart_generates π φ none h0
    apply top_unique
    rw [← hg]
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨(_ | i), rfl⟩
    · change r.image.atGen (s none) / r.image.atGen (s none) ∈ _
      rw [div_self h0]
      exact one_mem _
    · apply IntermediateField.subset_adjoin
      exact ⟨i, atGen_extendFn _ _⟩

end Q474.Geometry

