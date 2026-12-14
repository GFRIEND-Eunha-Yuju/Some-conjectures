import Q474.Geometry.ProjectiveUnits
import OAI.NumberTheory.Vojta.Geometry.Logarithmic.Boundary
import OAI.NumberTheory.Vojta.Geometry.LineBundle.Big
import OAI.NumberTheory.Transcendence.Geo.Proj.AmpleRel
import OAI.NumberTheory.Transcendence.Geo.Proj.Dimension
import OAI.NumberTheory.Transcendence.Geo.Smooth.Reduced
import OAI.NumberTheory.Vojta.Geometry.Logarithmic.Volume

/-! The boundary, dimension and rational coordinates of the all-units
chart. Its height is measured by the ordinary tautological line. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OAI.NumberTheory.Transcendence LineBundle
open OAI.NumberTheory.Vojta.Geometry
namespace Q474.Geometry

variable {K α : Type} [Field K] [Fintype α] {T X : Scheme.{0}} [IsIntegral X]

private theorem coordinate_boundary {L : X.Line} (s : α → X.Raw)
    (hs : L.Generates s) (h : ∃ x : X, ∀ i, IsUnit (s i x)) :
    ∃ B : X.IdealSheafData, B.IsCartier ∧
      ∀ x : X, x ∉ B.support ↔ ∀ i, IsUnit (s i x) := by
  classical
  have aux (a : Finset α) :
      ∃ (M : X.Line) (b : X.Raw), M.Reg b ∧
        ∀ x : X, IsUnit (b x) ↔ ∀ i ∈ a, IsUnit (s i x) := by
    induction a using Finset.induction_on with
    | empty => exact ⟨1, 1, reg_one _, fun x => by simp⟩
    | @insert i a _ ih =>
      obtain ⟨M, b, hb, hunit⟩ := ih
      refine ⟨L * M, s i * b, (hs.reg i).mul hb, ?_⟩
      intro x
      rw [Pi.mul_apply, IsUnit.mul_iff, hunit, Finset.forall_mem_insert]
  obtain ⟨M, b, hb, hunit⟩ := aux Finset.univ
  simp only [Finset.mem_univ, forall_true_left] at hunit
  obtain ⟨x, hx⟩ := h
  have hne := (hb x).atGen_ne_zero ((hunit x).mpr hx)
  obtain ⟨B, hB⟩ := Scheme.IdealSheafData.exists_ideal_line hb
  have hcuts : Cuts B M b := ⟨hb, hB⟩
  refine ⟨B, hcuts.isCartier ?_, fun y => hcuts.isUnit_iff.symm.trans (hunit y)⟩
  intro y
  apply mem_nonZeroDivisors_of_ne_zero
  intro hz
  exact mul_ne_zero (M.coeff_ne_zero y) hne (by rw [← (hb y).toFn, hz, map_zero])

set_option maxHeartbeats 2200000 in
theorem torus_frame [IsIntegral T] (π : X ⟶ Sp K)
    (φ : X ⟶ PSpace (Option α)) [Mono (prod.lift π φ)]
    (e : T ⟶ X) [IsDominant e] (u : α → T.Rawˣ)
    (hreg : ∀ i x, T.RegAt x (u i).val)
    (hφ : PSpace.HasCoords (e ≫ φ) (fun j => j.elim 1 (fun i => (u i).val)))
    (hmem : ∀ x : X, x ∈ Set.range e ↔ ∀ i, IsUnit (φ.rawMap (PSpace.X i) x)) :
    ∃ (B : X.IdealSheafData) (f : α → X.Raw), B.IsCartier ∧
      (B.support : Set X) = (Set.range e)ᶜ ∧
      (∀ i, X.RegOn (Set.range e) (f i)) ∧
      (∀ i x, x ∈ Set.range e → IsUnit (f i x)) ∧
      (∀ i, e.rawMap (f i) = (u i).val) ∧
      (letI := π.spFn.toAlgebra
       IntermediateField.adjoin K (Set.range fun i => X.atGen (f i)) = ⊤) := by
  let s := fun i => φ.rawMap (PSpace.X i)
  let a := fun j : Option α => j.elim 1 (fun i => (u i).val)
  have hs := PSpace.generates_pull_X φ
  have hu := (hmem (e (genericPoint T))).mp (Set.mem_range_self _)
  obtain ⟨B, hb, he⟩ := coordinate_boundary s hs ⟨_, hu⟩
  let U : X.Opens := ⟨⋂ i, (X.unitOpen (s i) : Set X),
    isOpen_iInter_of_finite (fun i => (X.unitOpen (s i)).isOpen)⟩
  have heU : Set.range e = (U : Set X) := by
    ext x
    rw [hmem]
    exact (forall_congr' (fun i => (hs.reg i).mem_unitOpen.symm)).trans Set.mem_iInter.symm
  have hU (i) (x : X) (hx : x ∈ U) : IsUnit (s i x) :=
    (hs.reg i).mem_unitOpen.mp (Set.mem_iInter.mp hx i)
  let f := fun i : α => (1 : X.Line).extendFn
    (X.atGen (s (some i)) / X.atGen (s none))
  obtain ⟨hf, hf'⟩ := reg_generators_unit φ U hU
  have h0 := (hs.reg none (e (genericPoint T))).atGen_ne_zero (hu none)
  refine ⟨B, f, hb, ?_, heU.symm ▸ hf, heU.symm ▸ hf', ?_, ?_⟩
  · ext x
    change x ∈ B.support ↔ x ∉ Set.range e
    rw [hmem, ← he x, not_not]
  · intro i
    have hr : (1 : T.Line).Reg (e.rawMap (f i)) := fun w =>
      T.regAt_𝒪.mpr ((hf i _ (heU ▸ Set.mem_range_self w)).map e w)
    apply hr.eq_of_atGen_eq (fun w => T.regAt_𝒪.mpr (hreg i w))
    rw [e.atGen_rawMap, atGen_extendFn, map_div₀, ← e.atGen_rawMap, ← e.atGen_rawMap]
    have eq (j) : hφ.unit.val * e.rawMap (s j) = a j := by
      have hj := hφ.unit_mul j
      rw [Scheme.Hom.comp_rawMap, RingHom.comp_apply] at hj
      exact hj
    have e₁ := congrArg T.atGen (eq (some i))
    have e₀ := congrArg T.atGen (eq none)
    change T.atGen (_ * _) = T.atGen (1 : T.Raw) at e₀
    rw [map_mul, map_one] at e₀
    rw [map_mul] at e₁
    refine (div_eq_iff ?_).mpr ?_
    · intro hz
      rw [hz, mul_zero] at e₀
      exact zero_ne_one e₀
    · change _ = T.atGen (a (some i)) * _
      rw [← e₁, mul_right_comm, e₀, one_mul]
  · let _ := π.spFn.toAlgebra
    have hg := projective_chart_generates π φ none h0
    apply top_unique
    rw [← hg]
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨(_ | i), rfl⟩
    · change X.atGen (s none) / X.atGen (s none) ∈ _
      rw [div_self h0]
      exact one_mem _
    · apply IntermediateField.subset_adjoin
      exact ⟨i, atGen_extendFn _ _⟩

theorem projective_torus_ambient (K α : Type) [Field K] [Fintype α] :
    ∃ _ : IsIntegral (Sp K ⨯ PSpace (Option α)),
    SmoothN (prod.fst : Sp K ⨯ PSpace (Option α) ⟶ Sp K) (Fintype.card α) ∧
    Big (PSpace.relO1 (Sp K) (Option α)) := by
  have := Smooth.isReduced (prod.fst : Sp K ⨯ PSpace (Option α) ⟶ Sp K)
  have := isIntegral_of_irreducibleSpace_of_isReduced (Sp K ⨯ PSpace (Option α))
  refine ⟨inferInstance, ⟨inferInstance, ?_⟩, ?_⟩
  · intro x
    rw [PSpace.rdim_fst, Nat.card_eq_fintype_card, Fintype.card_option,
      Nat.add_sub_cancel]
  · exact (PSpace.isVeryAmple_relO1 (Option α) (Sp K)).isRelAmple.isAmple.big

end Q474.Geometry
