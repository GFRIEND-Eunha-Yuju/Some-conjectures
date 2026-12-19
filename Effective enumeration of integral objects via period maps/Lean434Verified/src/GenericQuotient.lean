import CoarseShrink
import Mathlib.RingTheory.Invariant.Basic
import OAI.NumberTheory.Transcendence.Geo.An.InvariantCover

/-! # Affine finite group quotients and geometric orbits

The group acts on the coordinate ring. Its maps on the spectrum therefore
act on the right. The orbit argument uses no characteristic restriction:
a single polynomial encodes a finite family of potential separating elements.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Bridge434.Cech
open OAI.NumberTheory.Transcendence Positive.PathGeneration

namespace Positive.Active.GenericQuotient

section Algebra
open Polynomial
variable (G : Type*) [Group G] [Finite G]
variable {B K : Type*} [CommRing B] [MulSemiringAction G B] [CommRing K] [IsDomain K]

/-- On a single element, evaluate the common orbit polynomial at its image under `y`. -/
private theorem match_element (x y : B →+* K)
    (h : ∀ b : B, (∀ g : G, g • b = b) → x b = y b) (b : B) :
    ∃ g : G, x (g • b) = y b := by
  classical
  let := Fintype.ofFinite G
  have he : (MulSemiringAction.charpoly G b).map x = (MulSemiringAction.charpoly G b).map y := by
    apply Polynomial.ext
    intro n
    rw [coeff_map, coeff_map]
    exact h _ (MulSemiringAction.smul_coeff_charpoly b n)
  have hz : ((MulSemiringAction.charpoly G b).map x).eval (y b) = 0 := by
    rw [he, eval_map_apply, MulSemiringAction.eval_charpoly, map_zero]
  rw [MulSemiringAction.charpoly_eq, Polynomial.map_prod, eval_prod] at hz
  obtain ⟨g, -, hg⟩ := Finset.prod_eq_zero_iff.mp hz
  exact ⟨g, (sub_eq_zero.mp (by simpa using hg : y b - x (g • b) = 0)).symm⟩

/-- A single group element works on the entire ring, even in wild characteristic.
If each `g` fails on some `z g`, put those witnesses in distinct coefficients. -/
theorem match_hom (x y : B →+* K)
    (h : ∀ b : B, (∀ g : G, g • b = b) → x b = y b) :
    ∃ g : G, ∀ b : B, x (g • b) = y b := by
  classical
  let := Fintype.ofFinite G
  by_contra! hn
  choose z hz using hn
  let i : G → ℕ := fun g => (Fintype.equivFin G g).val
  have hi : Function.Injective i := Fin.val_injective.comp (Fintype.equivFin G).injective
  let p : B[X] := ∑ g : G, monomial (i g) (z g)
  have hp (g : G) : p.coeff (i g) = z g := by
    simp [p, finsetSum_coeff, coeff_monomial, hi.eq_iff]
  have hmap (q : B[X]) (hq : ∀ g : G, g • q = q) : q.map x = q.map y := by
    apply Polynomial.ext
    intro n
    rw [coeff_map, coeff_map]
    exact h _ (fun g => by rw [← coeff_smul, hq g])
  obtain ⟨g, hg⟩ := match_element G (mapRingHom x) (mapRingHom y) hmap p
  change (g • p).map x = p.map y at hg
  apply hz g
  simpa only [coeff_map, coeff_smul, hp] using congrArg (fun q : K[X] => q.coeff (i g)) hg

/-- An arbitrary presentation of the invariants suffices. `SMulCommClass`
ensures the image is fixed, `IsInvariant` gives the converse. -/
theorem invariant_fiber_iff {A : Type*} [CommRing A] [Algebra A B]
    [SMulCommClass G A B] [Algebra.IsInvariant A B G] (x y : B →+* K) :
    x.comp (algebraMap A B) = y.comp (algebraMap A B) ↔
      ∃ g : G, ∀ b : B, x (g • b) = y b := by
  constructor
  · intro e
    apply match_hom G x y
    intro b hb
    obtain ⟨a, rfl⟩ := Algebra.IsInvariant.isInvariant (A := A) b hb
    exact DFunLike.congr_fun e a
  · rintro ⟨g, hg⟩
    exact RingHom.ext fun a => by simpa only [RingHom.comp_apply, smul_algebraMap] using hg (algebraMap A B a)

/-- Different orbits are separated by one element of the actual fixed ring. -/
theorem invariant_separates (x y : B →+* K)
    (h : ¬ ∃ g : G, ∀ b : B, x (g • b) = y b) :
    ∃ a : FixedPoints.subring B G, x a ≠ y a := by
  by_contra! hn
  exact h (match_hom G x y fun b hb => hn ⟨b, hb⟩)

end Algebra

section Spectrum
universe u
variable (G : Type*) [Group G] (B : Type u) [CommRing B] [MulSemiringAction G B]

/-- The canonical affine quotient by the given action. -/
def quotientMap : Sp B ⟶ Sp (FixedPoints.subring B G) :=
  Sp.map (algebraMap (FixedPoints.subring B G) B)

/-- The right action on the affine scheme induced by the left action on `B`. -/
def actionMap (g : G) : Sp B ⟶ Sp B := Sp.map (MulSemiringAction.toRingHom G B g)

@[simp] theorem action_one : actionMap G B 1 = 𝟙 (Sp B) := by
  unfold actionMap
  rw [show MulSemiringAction.toRingHom G B 1 = RingHom.id B from
    RingHom.ext (one_smul G), Sp.map_id]

theorem action_mul (g h : G) :
    actionMap G B g ≫ actionMap G B h = actionMap G B (g * h) := by
  unfold actionMap
  rw [← Sp.map_comp]
  exact congrArg Sp.map (RingHom.ext fun b => (mul_smul g h b).symm)

instance action_isIso (g : G) : IsIso (actionMap G B g) :=
  ⟨⟨actionMap G B g⁻¹, by rw [action_mul, mul_inv_cancel, action_one],
    by rw [action_mul, inv_mul_cancel, action_one]⟩⟩

@[reassoc (attr := simp)]
theorem action_quotient (g : G) : actionMap G B g ≫ quotientMap G B = quotientMap G B := by
  unfold actionMap quotientMap
  rw [← Sp.map_comp]
  exact congrArg Sp.map (RingHom.ext fun a => a.property g)

private theorem fixed_invariant : Algebra.IsInvariant (FixedPoints.subring B G) B G :=
  ⟨fun b hb => ⟨⟨b, hb⟩, rfl⟩⟩

variable [Finite G]

theorem integral_inclusion : Algebra.IsIntegral (FixedPoints.subring B G) B := by
  have := fixed_invariant G B
  exact Algebra.IsInvariant.isIntegral _ _ G

/-- Finite type over the fixed ring promotes integrality to finiteness. -/
theorem finite_map [Algebra.FiniteType (FixedPoints.subring B G) B] :
    IsFinite (quotientMap G B) := by
  have := integral_inclusion G B
  exact (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr Algebra.IsIntegral.finite)

variable {B}

/-- Fibres on field-valued points are orbits, including in positive characteristic.
The parameter ring may even be any domain. -/
theorem fiber_iff_orbit {K : Type u} [CommRing K] [IsDomain K] (x y : Sp K ⟶ Sp B) :
    x ≫ quotientMap G B = y ≫ quotientMap G B ↔ ∃ g : G, x ≫ actionMap G B g = y := by
  have := fixed_invariant G B
  constructor
  · intro h
    unfold quotientMap at h
    rw [← Sp.map_pre x, ← Sp.map_pre y, ← Sp.map_comp, ← Sp.map_comp] at h
    have e := congrArg Sp.pre h
    rw [Sp.pre_map, Sp.pre_map] at e
    obtain ⟨g, hg⟩ := (invariant_fiber_iff G (Sp.pre x) (Sp.pre y)).mp e
    refine ⟨g, ?_⟩
    unfold actionMap
    rw [← Sp.map_pre x, ← Sp.map_comp, ← Sp.map_pre y]
    exact congrArg Sp.map (RingHom.ext hg)
  · rintro ⟨g, rfl⟩
    rw [Category.assoc, action_quotient]

/-- Every geometric point of the fixed-ring spectrum lifts. -/
theorem lift_geometric (B : Type u) [CommRing B] [MulSemiringAction G B]
    {K : Type u} [Field K] [IsAlgClosed K] (z : Sp K ⟶ Sp (FixedPoints.subring B G)) :
    ∃ x : Sp K ⟶ Sp B, x ≫ quotientMap G B = z := by
  let f := algebraMap (FixedPoints.subring B G) B
  have hi : f.IsIntegral := (integral_inclusion G B).1
  have hk : RingHom.ker f ≤ RingHom.ker (Sp.pre z) := by
    intro a ha
    have h0 : a = 0 := Subtype.ext (RingHom.mem_ker.mp ha)
    exact h0.symm ▸ Ideal.zero_mem _
  obtain ⟨x, hx⟩ := lift_algClosed_of_integral hi (Sp.pre z) hk
  refine ⟨Sp.map x, ?_⟩
  change Sp.map x ≫ Sp.map f = z
  rw [← Sp.map_comp, hx, Sp.map_pre]

/-- For two families over a domain, a single nonempty principal open of the
parameter spectrum separates all field-valued specializations at once. -/
theorem separate_on_open {C : Type u} [CommRing C] [IsDomain C] (x y : B →+* C)
    (h : ¬ ∃ g : G, ∀ b : B, x (g • b) = y b) :
    ∃ a : FixedPoints.subring B G,
      (PrimeSpectrum.basicOpen (x a - y a) : Set (PrimeSpectrum C)).Nonempty ∧
      ∀ (K : Type u) [Field K] (z : C →+* K),
        Sp.map z default ∈ PrimeSpectrum.basicOpen (x a - y a) →
        Sp.map (z.comp x) ≫ quotientMap G B ≠ Sp.map (z.comp y) ≫ quotientMap G B := by
  obtain ⟨a, ha⟩ := invariant_separates G x y h
  refine ⟨a, ?_, ?_⟩
  · by_contra he
    exact ha (sub_eq_zero.mp (isNilpotent_iff_eq_zero.mp
      ((PrimeSpectrum.basicOpen_eq_bot_iff _).mp
        ((TopologicalSpace.Opens.not_nonempty_iff_eq_bot _).mp he))))
  · intro K _ z hz e
    obtain ⟨g, hg⟩ := (fiber_iff_orbit G _ _).mp e
    unfold actionMap at hg
    rw [← Sp.map_comp] at hg
    have eq := congrArg Sp.pre hg
    rw [Sp.pre_map, Sp.pre_map] at eq
    have ev : z (x (g • (a : B))) = z (y a) := DFunLike.congr_fun eq (a : B)
    rw [a.property g] at ev
    apply (PrimeSpectrum.mem_basicOpen _ _).mp hz
    change z (x a - y a) ∈ (default : Sp K).asIdeal
    rw [map_sub, ev, sub_self]
    exact Ideal.zero_mem _

/-- Topological surjectivity also holds without finite type. -/
theorem surjective_map (B : Type u) [CommRing B] [MulSemiringAction G B] :
    Function.Surjective (quotientMap G B) := by
  have hi : (algebraMap (FixedPoints.subring B G) B).IsIntegral := (integral_inclusion G B).1
  exact hi.comap_surjective (fun _ _ e => Subtype.ext e)

/-- The prime-ideal version is used only for topology and shrinking. -/
theorem prime_fiber (x y : Sp B) (he : quotientMap G B x = quotientMap G B y) :
    ∃ g : G, actionMap G B g x = y := by
  have := fixed_invariant G B
  have hx : x.asIdeal.IsPrime := x.isPrime
  have hy : y.asIdeal.IsPrime := y.isPrime
  obtain ⟨g, hg⟩ := Algebra.IsInvariant.exists_smul_of_under_eq (FixedPoints.subring B G) B G
    x.asIdeal y.asIdeal (congrArg PrimeSpectrum.asIdeal he)
  refine ⟨g⁻¹, PrimeSpectrum.ext ?_⟩
  rw [hg]
  apply Ideal.ext
  intro b
  change g⁻¹ • b ∈ x.asIdeal ↔ _
  exact Ideal.mem_pointwise_smul_iff_inv_smul_mem.symm

/-- Remove the image of the bad closed set. The inverse image of the resulting
open is saturated, and contains the intersection of all translates of `V`.
No irreducibility, reducedness or generic freeness is needed here. -/
theorem dense_saturated_open (V : (Sp B).Opens) (hd : Dense (V : Set (Sp B))) :
    ∃ W : (Sp (FixedPoints.subring B G)).Opens,
      Dense (W : Set (Sp (FixedPoints.subring B G))) ∧ Dense (↑(quotientMap G B ⁻¹ᵁ W) : Set (Sp B)) ∧
      quotientMap G B ⁻¹ᵁ W ≤ V := by
  let q := quotientMap G B
  have hcl : IsClosedMap q := PrimeSpectrum.isClosedMap_comap_of_isIntegral
    (algebraMap (FixedPoints.subring B G) B) (integral_inclusion G B).1
  let W : (Sp (FixedPoints.subring B G)).Opens :=
    ⟨(q '' (V : Set (Sp B))ᶜ)ᶜ, (hcl _ V.isOpen.isClosed_compl).isOpen_compl⟩
  let T : G → Set (Sp B) := fun g => actionMap G B g ⁻¹' (V : Set (Sp B))
  have ht : Dense (⋂₀ Set.range T) := by
    apply (Set.finite_range T).dense_sInter
    · rintro _ ⟨g, rfl⟩
      exact V.isOpen.preimage (actionMap G B g).continuous
    · rintro _ ⟨g, rfl⟩
      exact hd.preimage (actionMap G B g).isOpenMap
  have hw : Dense (↑(q ⁻¹ᵁ W) : Set (Sp B)) := by
    apply ht.mono
    intro x hx
    change q x ∉ q '' (V : Set (Sp B))ᶜ
    rintro ⟨y, hy, he⟩
    obtain ⟨g, rfl⟩ := prime_fiber G x y he.symm
    exact hy (Set.mem_sInter.mp hx _ (Set.mem_range_self g))
  refine ⟨W, ?_, hw, ?_⟩
  · have hq : DenseRange q := (surjective_map G B).denseRange
    exact (hq.dense_image q.continuous hw).mono (Set.image_preimage_subset _ _)
  · intro x hx
    by_contra hn
    exact hx ⟨x, hn, rfl⟩

/-- On an integral affine scheme every nonempty open contains the full
inverse image of a nonempty open of the quotient. -/
theorem nonempty_saturated_open [IsDomain B] (V : (Sp B).Opens)
    (hv : (V : Set (Sp B)).Nonempty) :
    ∃ W : (Sp (FixedPoints.subring B G)).Opens,
      (W : Set (Sp (FixedPoints.subring B G))).Nonempty ∧ (↑(quotientMap G B ⁻¹ᵁ W) : Set (Sp B)).Nonempty ∧
      quotientMap G B ⁻¹ᵁ W ≤ V := by
  obtain ⟨W, _, hw, hle⟩ := dense_saturated_open G V (V.isOpen.dense hv)
  obtain ⟨x,hx⟩ := hw.nonempty
  exact ⟨W, ⟨_, hx⟩, ⟨x,hx⟩, hle⟩

/-- A faithful finite action on a domain admits a nonempty saturated open
inside any prescribed nonempty open where the action maps are pairwise
separated at every field-valued point. Faithfulness is only used here. -/
theorem free_over_nonempty_open [IsDomain B] [FaithfulSMul G B]
    (V : (Sp B).Opens) (hv : (V : Set (Sp B)).Nonempty) :
    ∃ W : (Sp (FixedPoints.subring B G)).Opens,
      (↑(quotientMap G B ⁻¹ᵁ W) : Set (Sp B)).Nonempty ∧ quotientMap G B ⁻¹ᵁ W ≤ V ∧
      ∀ (K : Type u) [Field K] (x : Sp K ⟶ Sp B), quotientMap G B (x default) ∈ W →
        Function.Injective (fun g : G => x ≫ actionMap G B g) := by
  let I := {i : G × G // i.1 ≠ i.2}
  have sep (i : I) : ∃ b : B, i.val.1 • b ≠ i.val.2 • b := by
    by_contra! hn
    exact i.property (eq_of_smul_eq_smul hn)
  choose b hb using sep
  let a (i : I) := i.val.1 • b i - i.val.2 • b i
  let T (i : I) : Set (Sp B) := (PrimeSpectrum.basicOpen (a i) : Set (PrimeSpectrum B))
  have ho : ∀ t ∈ Set.range T, IsOpen t := by
    rintro _ ⟨i, rfl⟩
    exact (PrimeSpectrum.basicOpen (a i)).isOpen
  have hd : Dense (⋂₀ Set.range T) := by
    apply (Set.finite_range T).dense_sInter ho
    rintro _ ⟨i, rfl⟩
    apply (ho _ (Set.mem_range_self i)).dense
    by_contra he
    have hn := (TopologicalSpace.Opens.not_nonempty_iff_eq_bot (PrimeSpectrum.basicOpen (a i))).mp he
    exact hb i (sub_eq_zero.mp (isNilpotent_iff_eq_zero.mp
      ((PrimeSpectrum.basicOpen_eq_bot_iff _).mp hn)))
  let U : (Sp B).Opens := ⟨(V : Set (Sp B)) ∩ ⋂₀ Set.range T,
    V.isOpen.inter ((Set.finite_range T).isOpen_sInter ho)⟩
  have hu : (U : Set (Sp B)).Nonempty := by
    obtain ⟨z, hz, hz'⟩ := hd.inter_open_nonempty _ V.isOpen hv
    exact ⟨z, hz, hz'⟩
  obtain ⟨W, -, hw, hle⟩ := nonempty_saturated_open G U hu
  refine ⟨W, hw, fun _ h => (hle h).1, ?_⟩
  intro K _ x hx g h eq
  by_contra hne
  let i : I := ⟨(g,h), hne⟩
  have hm : x default ∈ T i := Set.mem_sInter.mp (hle hx).2 _ (Set.mem_range_self i)
  apply (PrimeSpectrum.mem_basicOpen (a i) _).mp hm
  change x ≫ actionMap G B g = x ≫ actionMap G B h at eq
  unfold actionMap at eq
  rw [← Sp.map_pre x, ← Sp.map_comp, ← Sp.map_comp] at eq
  have he := congrArg Sp.pre eq
  rw [Sp.pre_map, Sp.pre_map] at he
  have he' : Sp.pre x (g • b i) = Sp.pre x (h • b i) := DFunLike.congr_fun he (b i)
  rw [← Sp.map_pre x]
  change Sp.pre x (g • b i - h • b i) ∈ (default : Sp K).asIdeal
  rw [map_sub, he', sub_self]
  exact Ideal.zero_mem _

end Spectrum

section Atlas
universe u
variable {S Z : Scheme.{u}} {R : Atlas S} {B : Type u} [CommRing B]
  {G : Type*} [Group G] [Finite G] [MulSemiringAction G B]

/-- The geometric input of `coarse_shrink_of_orbits`, from actual sections of
`R.s` over the good open. Only the action maps need to be realized by arrows.
Arrows need not be unique, and the sections need not be defined elsewhere. -/
theorem geometric_of_sections (c : R.U ⟶ Z) (V : R.U.Opens)
    (e : R.U ≅ Sp B) (d : Z ≅ Sp (FixedPoints.subring B G))
    (hc : c ≫ d.hom = e.hom ≫ quotientMap G B)
    (σ : G → (V.toScheme ⟶ R.R)) (hs : ∀ g, σ g ≫ R.s = V.ι)
    (ht : ∀ g, σ g ≫ R.t ≫ e.hom = V.ι ≫ e.hom ≫ actionMap G B g)
    (K : Type u) [Field K] (x y : Sp K ⟶ R.U) (hx : x default ∈ V) (he : x ≫ c = y ≫ c) :
    ∃ r : Sp K ⟶ R.R, r ≫ R.s = x ∧ r ≫ R.t = y := by
  have eq : (x ≫ e.hom) ≫ quotientMap G B = (y ≫ e.hom) ≫ quotientMap G B := by
    rw [Category.assoc, Category.assoc, ← hc, ← Category.assoc, he, Category.assoc]
  obtain ⟨g, hg⟩ := (fiber_iff_orbit G _ _).mp eq
  have hr : Set.range x ⊆ Set.range V.ι := by
    rw [V.range_ι]
    rintro _ ⟨z, rfl⟩
    rwa [Subsingleton.elim z (default : Sp K)]
  refine ⟨IsOpenImmersion.lift V.ι x hr ≫ σ g, ?_, ?_⟩
  · rw [Category.assoc, hs, IsOpenImmersion.lift_fac]
  · apply (cancel_mono e.hom).mp
    rw [Category.assoc, Category.assoc, ht, IsOpenImmersion.lift_fac_assoc,
      ← Category.assoc, hg]

end Atlas

#print axioms match_hom
#print axioms fiber_iff_orbit
#print axioms lift_geometric
#print axioms separate_on_open
#print axioms finite_map
#print axioms prime_fiber
#print axioms dense_saturated_open
#print axioms nonempty_saturated_open
#print axioms free_over_nonempty_open
#print axioms geometric_of_sections

end Positive.Active.GenericQuotient
end
