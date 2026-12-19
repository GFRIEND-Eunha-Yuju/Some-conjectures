import TestPower60PositiveChart
import Mathlib.AlgebraicGeometry.Morphisms.IsIso
import Mathlib.AlgebraicGeometry.Morphisms.Separated

/-! Shrink a birational chart on a projective modification of an affine scheme.
The ample unit locus upstairs is exactly the full inverse image of a principal
open downstairs, not just a dense open subset of that inverse image. -/
noncomputable section
namespace Q478.Power60
open AlgebraicGeometry CategoryTheory Set
open OAI.NumberTheory.Transcendence
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 7500
set_option synthInstance.maxHeartbeats 650000

variable {X Y U : Scheme.{0}}

/-- A dense open section exhausts the entire inverse image by separatedness. -/
theorem dense_section_open (p : Y ⟶ X) [IsSeparated p] (V : X.Opens)
    (i : V.toScheme ⟶ Y) [IsOpenImmersion i] [IsDominant i] (e : i ≫ p = V.ι) :
    IsIso (p ∣_ V) ∧ range i = (p ⁻¹ᵁ V : Set Y) := by
  let T := p ⁻¹ᵁ V
  have sub : range i ⊆ range T.ι := by
    rw [T.range_ι]
    rintro _ ⟨z, rfl⟩
    change p (i z) ∈ V
    rw [← Scheme.Hom.comp_apply, e]
    exact z.property
  let l := IsOpenImmersion.lift T.ι i sub
  have le : l ≫ T.ι = i := IsOpenImmersion.lift_fac ..
  have : IsDominant (l ≫ T.ι) := by rw [le]; infer_instance
  have := IsDominant.of_comp_of_isOpenImmersion l T.ι
  have el : l ≫ (p ∣_ V) = 𝟙 _ := by
    rw [← cancel_mono V.ι, Category.assoc, morphismRestrict_ι, ← Category.assoc, le, e,
      Category.id_comp]
  have : IsClosedImmersion (l ≫ (p ∣_ V)) := by rw [el]; infer_instance
  have := IsClosedImmersion.of_comp l (p ∣_ V)
  have := surjective_of_isDominant_of_isClosed_range l l.isClosedMap.isClosed_range
  have : IsIso l := (isIso_iff_isOpenImmersion_and_surjective _).mpr ⟨inferInstance, inferInstance⟩
  constructor
  · have r : p ∣_ V = inv l := by rw [← cancel_epi l, el, IsIso.hom_inv_id]
    rw [r]; infer_instance
  · rw [← le]
    change range (T.ι ∘ l) = (T : Set Y)
    rw [Set.range_comp, l.surjective.range_eq, Set.image_univ, T.range_ι]

/-- Multiply the given ample section by a scalar pulled back from the base. -/
theorem ampleUnit_basic {A : Y.Line} {s : Y.Raw} (ha : A.IsAmple) (hs : A.Reg s)
    (p : Y ⟶ X) (f : Γ(X, ⊤)) (h : p ⁻¹ᵁ X.basicOpen f ≤ Y.unitOpen s) :
    Scheme.AmpleUnit (p ⁻¹ᵁ X.basicOpen f : Set Y) := by
  let b := Y.rawOf ⊤ (p.appTop f)
  have hb : (1 : Y.Line).Reg b := fun y => (Y.regOn_rawOf ⊤ (p.appTop f) y trivial).line
  have ht : A.Reg (s * b) := by simpa only [mul_one] using hs.mul hb
  have e : Y.unitOpen (s * b) = p ⁻¹ᵁ X.basicOpen f := by
    rw [Scheme.unitOpen_mul, show Y.unitOpen b = Y.basicOpen (p.appTop f) from
      Y.unitOpen_rawOf _ _, ← p.preimage_basicOpen_top, inf_eq_right.mpr h]
  exact ⟨A, _, ha, ht, fun y => ht.mem_unitOpen.symm.trans (by rw [e]; rfl)⟩

lemma basicOpen_iff_notMem (f : Γ(X, ⊤)) (x : X) :
    x ∈ X.basicOpen f ↔ f ∉ (X.toSpecΓ x).asIdeal := by
  rw [← X.toSpecΓ_preimage_basicOpen]; rfl

/-- Find a principal open in a specified birational chart, avoiding a closed
point. Its inverse image is the unit locus of a section of an ample line. -/
theorem positive_basic_open [IsAffine X] [IrreducibleSpace X] [IrreducibleSpace Y]
    (p : Y ⟶ X) [IsProjective p] (a : U ⟶ Y) [IsOpenImmersion a]
    [IsOpenImmersion (a ≫ p)] [IsDominant (a ≫ p)]
    (x : X) (hx : IsClosed ({x} : Set X)) (hxg : genericPoint X ≠ x) :
    ∃ (f : Γ(X, ⊤)) (i : (X.basicOpen f).toScheme ⟶ Y),
      f ≠ 0 ∧ f ∈ (X.toSpecΓ x).asIdeal ∧ IsOpenImmersion i ∧ IsDominant i ∧
      i ≫ p = (X.basicOpen f).ι ∧ range i ⊆ range a ∧ IsIso (p ∣_ X.basicOpen f) ∧
      range i = (p ⁻¹ᵁ X.basicOpen f : Set Y) ∧ Scheme.AmpleUnit (range i) := by
  have := IsProjective.isProper p
  obtain ⟨u⟩ := (a ≫ p).denseRange.nonempty
  obtain ⟨v, ev⟩ := (genericPoint_specializes ((a ≫ p) u)).mem_open
    (a ≫ p).isOpenMap.isOpen_range (mem_range_self u)
  let O : X.Opens := ⟨{x}ᶜ, hx.isOpen_compl⟩
  have hv : a v ∈ a.opensRange ⊓ p ⁻¹ᵁ O := ⟨mem_range_self v, fun he => hxg (ev.symm.trans he)⟩
  obtain ⟨L, ha⟩ := IsProjective.exists_isAmple p
  obtain ⟨n, hn, s, hs, hv', _, hV⟩ := ha.exists_unitOpen_le hv
  let V := Y.unitOpen s
  have sub : range V.ι ⊆ range a := by
    rw [V.range_ι]
    exact fun _ hy => (hV hy).1
  have op : IsOpenImmersion (V.ι ≫ p) := by
    rw [← IsOpenImmersion.lift_fac a V.ι sub, Category.assoc]
    infer_instance
  let t : V.toScheme := ⟨a v, hv'⟩
  obtain ⟨f, hf, hf'⟩ := (isAffineOpen_top X).exists_basicOpen_le
    (V := (V.ι ≫ p).opensRange) ⟨(V.ι ≫ p) t, mem_range_self t⟩ trivial
  let D := X.basicOpen f
  have nf : f ≠ 0 := by
    intro he
    rw [he, X.basicOpen_zero] at hf'
    exact hf'
  have fx : f ∈ (X.toSpecΓ x).asIdeal := by
    by_contra he
    obtain ⟨w, hw⟩ := hf ((basicOpen_iff_notMem f x).mpr he)
    exact (hV w.property).2 hw
  have sub' : range D.ι ⊆ range (V.ι ≫ p) := by rw [D.range_ι]; exact hf
  let i := IsOpenImmersion.lift (V.ι ≫ p) D.ι sub' ≫ V.ι
  have ei : i ≫ p = D.ι := by unfold i; rw [Category.assoc, IsOpenImmersion.lift_fac]
  have di : IsDominant i := ⟨i.isOpenMap.isOpen_range.dense ⟨_, mem_range_self
    (⟨(V.ι ≫ p) t, hf'⟩ : D.toScheme)⟩⟩
  obtain ⟨iso, hi⟩ := dense_section_open p D i ei
  have iV : range i ⊆ (V : Set Y) := by
    rintro _ ⟨w, rfl⟩
    exact (IsOpenImmersion.lift (V.ι ≫ p) D.ι sub' w).property
  refine ⟨f, i, nf, fx, inferInstance, di, ei, fun _ hy => (hV (iV hy)).1, iso, hi, ?_⟩
  rw [hi]
  exact ampleUnit_basic (ha.pow hn) hs p f (show (p ⁻¹ᵁ D : Set Y) ⊆ V by rw [← hi]; exact iV)

#print axioms dense_section_open
#print axioms ampleUnit_basic
#print axioms positive_basic_open
end Q478.Power60
