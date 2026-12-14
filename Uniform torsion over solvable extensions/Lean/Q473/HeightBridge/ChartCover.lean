import Q473.HeightBridge.Frames

open Module

namespace Q473.Height

variable {F : Type*} [Field F] [CharZero F]

/-- In a stalk one can choose the translate before passing to the
function field. Only the constants zero and one are needed. -/
theorem exists_unit_coordinate {S : Type*} [CommRing S] [IsLocalRing S]
    (φ : S →+* F) (z : S) :
    ∃ w : S, IsUnit w ∧ ∃ c : ℚ, φ w = φ z + algebraMap ℚ F c := by
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self (-z) with h | h
  · exact ⟨z, by simpa using h, 0, by simp⟩
  · exact ⟨1 - -z, h, 1, by simp [add_comm]⟩

variable {X I : Type*} [TopologicalSpace X]
  {R : X → Type*} [∀ x, CommRing (R x)]

/-- The locus of points at which a function is represented by a unit
in the stalk. -/
def stalkUnitLocus (φ : ∀ x, R x →+* F) (z : F) : Set X :=
  {x | ∃ w : R x, IsUnit w ∧ φ x w = z}

/-- Finite data for the local coordinates in the height argument.
The indexing type stays small even for a large ambient space. -/
structure FiniteFrameAtlas (I : Type*) (φ : ∀ x, R x →+* F) where
  n : ℕ
  positive : 0 < n
  f : Fin n → I → F
  frame : Fin n → Basis I F Ω[F⁄ℚ]
  differentials : ∀ a i, KaehlerDifferential.D ℚ F (f a i) = frame a i
  chart : Fin n → Set X
  isOpen_chart : ∀ a, IsOpen (chart a)
  cover : ∀ x, ∃ a, x ∈ chart a
  units : ∀ a x, x ∈ chart a → ∀ i, x ∈ stalkUnitLocus φ (f a i)

instance {φ : ∀ x, R x →+* F} (atlas : FiniteFrameAtlas I φ) :
    NeZero atlas.n := ⟨Nat.ne_of_gt atlas.positive⟩

/-- Choose a translate on each stalk. The differential of the translated
coordinate agrees with the original differential in the function field. -/
theorem finiteFrameAtlas_of_stalks [CompactSpace X] [Nonempty X] [Fintype I]
    [∀ x, IsLocalRing (R x)] (φ : ∀ x, R x →+* F)
    (openUnits : ∀ z, IsOpen (stalkUnitLocus φ z))
    (coord : ∀ x, I → R x) (basis : X → Basis I F Ω[F⁄ℚ])
    (hd : ∀ x i, KaehlerDifferential.D ℚ F (φ x (coord x i)) = basis x i) :
    Nonempty (FiniteFrameAtlas I φ) := by
  classical
  have hshift (x : X) (i : I) : ∃ z : F, x ∈ stalkUnitLocus φ z ∧
      KaehlerDifferential.D ℚ F z = basis x i := by
    obtain ⟨w, hw, c, hc⟩ := exists_unit_coordinate (φ x) (coord x i)
    refine ⟨φ x w, ⟨w, hw, rfl⟩, ?_⟩
    rw [hc, shift_differential, hd]
  choose f hunit hframe using hshift
  let U (x : X) : Set X := ⋂ i, stalkUnitLocus φ (f x i)
  have ho (x : X) : IsOpen (U x) :=
    isOpen_iInter_of_finite fun i => openUnits (f x i)
  have hx (x : X) : x ∈ U x := Set.mem_iInter.mpr (hunit x)
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U ho
    (fun x _ => Set.mem_iUnion.mpr ⟨x, hx x⟩)
  have hcover (x : X) : ∃ a : ↥s, x ∈ U a.val := by
    obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
    exact ⟨⟨y, hy⟩, hxy⟩
  let e := Fintype.equivFin ↥s
  obtain ⟨a₀, _⟩ := hcover (Classical.arbitrary X)
  refine ⟨⟨Fintype.card ↥s, Nat.zero_lt_of_lt (e a₀).isLt,
    (fun a => f (e.symm a).val), (fun a => basis (e.symm a).val),
    (fun a => hframe (e.symm a).val), (fun a => U (e.symm a).val),
    (fun a => ho (e.symm a).val), ?_, ?_⟩⟩
  · intro x
    obtain ⟨a, ha⟩ := hcover x
    exact ⟨e a, by simpa only [Equiv.symm_apply_apply] using ha⟩
  · intro a x ha i
    exact Set.mem_iInter.mp ha i

theorem FiniteFrameAtlas.det_ne_zero [Fintype I] [DecidableEq I]
    {φ : ∀ x, R x →+* F} (atlas : FiniteFrameAtlas I φ)
    (β : Basis I F Ω[F⁄ℚ]) (a : Fin atlas.n) :
    β.det (fun i => (atlas.f a i)⁻¹ • KaehlerDifferential.D ℚ F (atlas.f a i)) ≠ 0 := by
  simpa only [map_zero, add_zero] using
    dlog_frame_det β (atlas.frame a) (atlas.f a) (atlas.differentials a) (fun _ => 0)

section Schemes

open AlgebraicGeometry

variable (Y : Scheme) [IsIntegral Y]

/-- The map from a stalk to the stalk at the generic point. -/
noncomputable def schemeGermMap (x : Y) : Y.presheaf.stalk x →+* Y.functionField :=
  algebraMap _ _

/-- A unit representative in one stalk spreads to the basic open of
a representative section. Its germ at the generic point is unchanged. -/
theorem isOpen_scheme_stalkUnitLocus (z : Y.functionField) :
    IsOpen (stalkUnitLocus (schemeGermMap Y) z) := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  obtain ⟨w, hw, hz⟩ := hx
  obtain ⟨U, hxU, g, hg⟩ := Y.presheaf.exists_germ_eq w
  let _ : Nonempty U := ⟨⟨x, hxU⟩⟩
  have hxg : x ∈ Y.basicOpen g := by
    rw [Y.mem_basicOpen g x hxU, hg]
    exact hw
  have heq : Y.germToFunctionField U g = z := by
    rw [← Y.algebraMap_germ_eq_germToFunctionField hxU g, hg]
    exact hz
  apply Filter.mem_of_superset ((Y.basicOpen g).isOpen.mem_nhds hxg)
  intro y hy
  have hyU := Y.basicOpen_le g hy
  refine ⟨Y.presheaf.germ U y hyU g, (Y.mem_basicOpen g y hyU).mp hy, ?_⟩
  exact (Y.algebraMap_germ_eq_germToFunctionField hyU g).trans heq

/-- On a quasi-compact integral scheme the openness assumption is automatic.
The remaining geometric input is a choice of regular coordinates whose
differentials form a basis at the generic point. -/
theorem finiteFrameAtlas_of_scheme [CompactSpace Y] [CharZero Y.functionField] [Fintype I]
    (coord : ∀ x : Y, I → Y.presheaf.stalk x)
    (basis : Y → Basis I Y.functionField Ω[Y.functionField⁄ℚ])
    (hd : ∀ x i, KaehlerDifferential.D ℚ Y.functionField
      (schemeGermMap Y x (coord x i)) = basis x i) :
    Nonempty (FiniteFrameAtlas I (schemeGermMap Y)) :=
  finiteFrameAtlas_of_stalks (schemeGermMap Y) (isOpen_scheme_stalkUnitLocus Y) coord basis hd

end Schemes

section LocalFrames

universe u

variable (S : Type u) [CommRing S] [Algebra ℚ S] [IsLocalRing S]

/-- Logarithmic differentials of units generate the actual stalk of
differentials. For a nonunit z use d(1 - z) = -dz in the local ring. -/
theorem span_stalk_dlog :
    Submodule.span S (Set.range fun w : Sˣ =>
      (↑(w⁻¹) : S) • KaehlerDifferential.D ℚ S (w : S)) = ⊤ := by
  let v (w : Sˣ) := (↑(w⁻¹) : S) • KaehlerDifferential.D ℚ S (w : S)
  have hunit (z : S) (hz : IsUnit z) :
      KaehlerDifferential.D ℚ S z ∈ Submodule.span S (Set.range v) := by
    obtain ⟨w, rfl⟩ := hz
    have h : v w ∈ Submodule.span S (Set.range v) :=
      Submodule.subset_span ⟨w, rfl⟩
    have hm := (Submodule.span S (Set.range v)).smul_mem (w : S) h
    simpa only [v, smul_smul, Units.mul_inv, one_smul] using hm
  rw [eq_top_iff, ← KaehlerDifferential.span_range_derivation ℚ S, Submodule.span_le]
  rintro _ ⟨z, rfl⟩
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self z with h | h
  · exact hunit z h
  · have hz := hunit (1 - z) h
    rw [map_sub, Derivation.map_one_eq_zero, zero_sub] at hz
    have hn := (Submodule.span S (Set.range v)).neg_mem hz
    rw [neg_neg] at hn
    exact hn

/-- Formal smoothness supplies projectivity. Over a local ring,
finite presentation and flatness let one extract a basis from the
generating family of unit logarithmic differentials. -/
theorem exists_smooth_stalk_dlog_basis [Algebra.FormallySmooth ℚ S]
    [Module.FinitePresentation S Ω[S⁄ℚ]] :
    ∃ (κ : Type u) (_ : Finite κ) (f : κ → Sˣ) (b : Basis κ S Ω[S⁄ℚ]),
      ∀ i, b i = (↑((f i)⁻¹) : S) • KaehlerDifferential.D ℚ S (f i : S) := by
  obtain ⟨κ, f, b, hb⟩ := Module.exists_basis_of_span_of_flat
    (fun w : Sˣ => (↑(w⁻¹) : S) • KaehlerDifferential.D ℚ S (w : S))
    (span_stalk_dlog S)
  exact ⟨κ, Module.Finite.finite_basis b, f, b, hb⟩

/-- In the essentially smooth case the finite presentation of the
cotangent module follows from finiteness and projectivity. -/
theorem exists_essentially_smooth_dlog_basis [Algebra.FormallySmooth ℚ S]
    [Algebra.EssFiniteType ℚ S] :
    ∃ (κ : Type u) (_ : Finite κ) (f : κ → Sˣ) (b : Basis κ S Ω[S⁄ℚ]),
      ∀ i, b i = (↑((f i)⁻¹) : S) • KaehlerDifferential.D ℚ S (f i : S) := by
  let _ : Module.FinitePresentation S Ω[S⁄ℚ] :=
    Module.finitePresentation_of_projective S Ω[S⁄ℚ]
  exact exists_smooth_stalk_dlog_basis S

omit [IsLocalRing S] in
/-- The local Jacobian is a unit relative to any local trivialization
of the cotangent sheaf. -/
theorem stalk_dlog_det_isUnit [Fintype I] [DecidableEq I]
    (β b : Basis I S Ω[S⁄ℚ]) (f : I → Sˣ)
    (hb : ∀ i, b i = (↑((f i)⁻¹) : S) • KaehlerDifferential.D ℚ S (f i : S)) :
    IsUnit (β.det fun i => (↑((f i)⁻¹) : S) • KaehlerDifferential.D ℚ S (f i : S)) := by
  rw [← funext hb]
  exact β.isUnit_det b

end LocalFrames

end Q473.Height
