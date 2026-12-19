import OAI.NumberTheory.Transcendence.Geo.Proj.AmpleAvoid
import OAI.NumberTheory.Transcendence.Geo.Proj.Projective
import OAI.NumberTheory.Transcendence.Geo.QC.CohBC
import OAI.NumberTheory.Transcendence.Geo.ModSh.Pull
import OAI.NumberTheory.Transcendence.Geo.Smooth.Dimension
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.LocalProperties.Submodule

/-! Untwisted algebraic vanishing. Only the heights over closed points enter:
cover each closed fibre by d affine opens, use properness to cover the whole
localization, then use flat base change to detect individual classes. -/
noncomputable section
namespace Q478.Kodaira60
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.ModSh
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 750000

variable {A : Type} [CommRing A] {Y : Scheme.{0}} [NoetherianSpace Y]
  (f : Y ⟶ Sp A) [IsProjective f] {d : ℕ}

include f in
/-- A d-open affine cover of a closed subset, inside the ambient scheme. -/
theorem affine_cover_closed {Z : Set Y} (hz : IsClosed Z) (h : ∀ y ∈ Z, Order.height y < d) :
    ∃ U : Fin d → Y.Opens, (∀ i, IsAffineOpen (U i)) ∧ ∀ y ∈ Z, ∃ i, y ∈ U i := by
  induction d generalizing Z with
  | zero => exact ⟨Fin.elim0, fun i ↦ i.elim0, fun y hy ↦ by simpa using h y hy⟩
  | succ d ih =>
    obtain ⟨S,hs,hc,hir,hcov⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible hz
    have := hs.to_subtype
    let g (i : S) := (hir i i.property).genericPoint
    have gen (i : S) : IsGenericPoint (g i) i.val :=
      (hir i i.property).isGenericPoint_genericPoint (hc i i.property)
    obtain ⟨V,hV,inc,-⟩ := IsProjective.exists_affine_finite f (U := ⊤)
      (Set.finite_range g) (fun _ _ ↦ trivial)
    have lt (y) (hy : y ∈ Z \ V) : Order.height y < d := by
      obtain ⟨s,hs',hy'⟩ := Set.mem_sUnion.mp (hcov ▸ hy.1 : y ∈ ⋃₀ S)
      let i : S := ⟨s,hs'⟩
      have hlt : y < g i := lt_of_le_not_ge ((gen i).specializes hy') fun hn ↦
        hy.2 ((show y ⤳ g i from hn).mem_open V.isOpen (inc (Set.mem_range_self _)))
      have hz' : g i ∈ Z := by rw [hcov]; exact Set.mem_sUnion.mpr ⟨s,hs',(gen i).mem⟩
      have hi := lt_of_le_of_lt (Order.height_add_one_le hlt) (h _ hz')
      rw [Nat.cast_succ] at hi
      exact lt_of_not_ge fun hn ↦ hi.not_ge (add_le_add hn le_rfl)
    obtain ⟨U,hu,hmem⟩ := ih (hz.sdiff V.isOpen) lt
    refine ⟨Fin.cons V U, Fin.cases hV hu, fun y hy ↦ ?_⟩
    by_cases hv : y ∈ V
    · exact ⟨0,hv⟩
    obtain ⟨i,hi⟩ := hmem y ⟨hy,hv⟩
    exact ⟨i.succ,hi⟩

private lemma vanish_at (m : Ideal A) [hm : m.IsMaximal]
    (hd : ∀ y, IsClosed ({f y} : Set (Sp A)) → Order.height y < d)
    {N : ModSh (pullback f (Sp.map (algebraMap A (Localization.AtPrime m)))).𝒪}
    (hn : N.QC) (j : ℤ) (hj : d ≤ j) : Subsingleton (N.H j) := by
  have := IsProjective.isProper f
  let B := Localization.AtPrime m
  let σ := algebraMap A B
  let a := Sp.map σ
  let p := pullback.fst f a
  let q := pullback.snd f a
  let x : Sp A := (⟨m,hm.isPrime⟩ : PrimeSpectrum A)
  have hx : IsClosed ({x} : Set (Sp A)) :=
    (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).mpr hm
  obtain ⟨U,hu,hmem⟩ := affine_cover_closed f (hx.preimage f.continuous) (d := d)
    (fun y hy ↦ hd y (by rw [show f y = x from hy]; exact hx))
  let V (i) := p ⁻¹ᵁ U i
  have hc : (⨆ i, V i) = ⊤ := by
    refine eq_top_iff.mpr fun z _ ↦ Opens.mem_iSup.mpr ?_
    have spec : f (p z) ⤳ x := by
      have eq : a (IsLocalRing.closedPoint B) = x :=
        PrimeSpectrum.ext (IsLocalization.AtPrime.under_maximalIdeal B m)
      change (pullback.fst f a ≫ f) z ⤳ x
      rw [pullback.condition, Scheme.Hom.comp_apply, ← eq]
      exact (IsLocalRing.specializes_closedPoint (q z)).map a.continuous
    let C : Set Y := (↑(⨆ i, U i) : Set Y)ᶜ
    by_contra no
    have mem : p z ∈ C := fun h ↦ no ((Opens.mem_iSup (s := U) (x := p z)).mp h)
    obtain ⟨t,ht,hft⟩ := spec.mem_closed
      (f.isClosedMap C (Opens.isOpen _).isClosed_compl) ⟨p z,mem,rfl⟩
    exact ht (Opens.mem_iSup.mpr (hmem t hft))
  have : IsAffineHom p := MorphismProperty.of_isPullback
    (P := @IsAffineHom) (IsPullback.of_hasPullback f a).flip (inferInstance : IsAffineHom a)
  have : IsProper q := MorphismProperty.of_isPullback
    (P := @IsProper) (IsPullback.of_hasPullback f a) (inferInstance : IsProper f)
  have : (pullback f a).IsSeparated := by
    rw [Scheme.isSeparated_iff, ← terminal.comp_from q]; infer_instance
  refine N.ab.vanishes_cover V hc (fun t ht ↦ hn.acyclicOn ?_) j (by simpa using hj)
  rw [Finset.inf_eq_iInf]
  exact IsAffineOpen.biInf (t : Set (Fin d)) t.finite_toSet ht (fun i _ ↦ (hu i).preimage p)

private lemma detect {B : Type} [CommRing B] [Algebra A B]
    (m : Ideal A) [m.IsMaximal] [IsLocalization.AtPrime B m]
    {M N : Type} [AddCommGroup M] [AddCommGroup N] [Module A M] [Module B N]
    {u : M → N} (h : IsBC (algebraMap A B) u) (hz : Subsingleton N)
    (x y : M) (hle : Module.eqIdeal A x y ≤ m) : False := by
  let : Module A N := Module.compHom N (algebraMap A B)
  have : IsScalarTower A B N := .of_algebraMap_smul (fun _ _ ↦ rfl)
  let l : M →ₗ[A] N := ⟨h.linearMap.toAddHom,h.map_smul⟩
  have : IsLocalizedModule m.primeCompl l :=
    (isLocalizedModule_iff_isBaseChange m.primeCompl B l).mpr (IsBC.isBaseChange h)
  obtain ⟨s,hs⟩ := (IsLocalizedModule.eq_iff_exists m.primeCompl l (x₁ := x) (x₂ := y)).mp
    (hz.elim _ _)
  exact s.2 (hle hs)

/-- No twist, no characteristic or smoothness assumption, and no finite-generation
assumption on the module. The height convention is dimension of the closure. -/
theorem relative_vanishing
    (hd : ∀ y, IsClosed ({f y} : Set (Sp A)) → Order.height y < d)
    {M : ModSh.{0,0,0} Y.𝒪} (hm : M.QC) (j : ℤ) (hj : d ≤ j) : Subsingleton (M.H j) := by
  let := M.scalar f.spSections
  refine ⟨fun x y ↦ ?_⟩
  by_contra ne
  obtain ⟨m,hmax,hle⟩ := (Module.eqIdeal A x y).exists_le_maximal
    ((Ideal.ne_top_iff_one _).mpr (by change ¬ (1 : A) • x = 1 • y; simpa using ne))
  let B := Localization.AtPrime m
  let σ := algebraMap A B
  let p := pullback.fst f (Sp.map σ)
  let g := pullback.snd f (Sp.map σ)
  have flat : σ.Flat := RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat B m.primeCompl)
  let N := p.map𝒪.pullMod M
  let := N.scalar g.spSections
  have hn : N.QC := (p.map𝒪.isBC_unitMod M).qc hm
  have h := (QC.flatBC (IsPullback.of_hasPullback f (Sp.map σ)) flat).module
    (p.map𝒪.unitMod M) hm (p.map𝒪.isBC_unitMod M) j
  exact detect m h (vanish_at f m hd hn j hj) x y hle

#print axioms affine_cover_closed
#print axioms relative_vanishing
end Q478.Kodaira60
