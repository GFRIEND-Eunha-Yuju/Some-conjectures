import Q473.CountBridge.Descent
import Q473.CountBridge.Specialize

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TopologicalSpace Q473.Height

namespace Q473.CountBridge

universe u

variable {k : Type u} [Field k] {X B : Scheme.{u}} (x : X ⟶ B)
  (β : B ⟶ ptSpec k) (target : ∀ (T Z : Scheme.{u}), (Z ⟶ T) → Prop)

/-- The geometric data over one field, without a degree hypothesis. -/
structure PowerMapFiber (n : ℕ) (L : Type u) [Field L] [Algebra k L] where
  Z : Scheme.{u}
  U : Scheme.{u}
  z : Z ⟶ ptSpec L
  ok : target _ _ z
  i : U ⟶ pullback (base x n ≫ β) (Spec.algebraMap k L)
  openImm : IsOpenImmersion i
  p : U ⟶ Z
  dominant : IsDominant p
  commutes : p ≫ z = i ≫ pullback.snd (base x n ≫ β) (Spec.algebraMap k L)

variable {x β target} {R : Type u} [CommRing R] [IsDomain R] [Algebra k R]
  [Algebra.FiniteType k R] {ι : Type*} [Fintype ι]

/-- Choose a closed point in the common nonvanishing locus and retain
the geometric data on that fiber. -/
theorem powerMap_of_specialization (n : ℕ) (d : ι → R) (hd : ∀ i, d i ≠ 0)
    (fibers : ∀ (L : Type u) [Field L] [Algebra k L] [FiniteDimensional k L] (φ : R →ₐ[k] L),
      (∀ i, φ (d i) ≠ 0) → Nonempty (PowerMapFiber x β target n L)) :
    Nonempty (PowerMap x β target) := by
  obtain ⟨L, hL, hA, hfin, φ, hφ⟩ := exists_finite_specialization_family k d hd
  let _ : FiniteDimensional k L := hfin
  obtain ⟨F⟩ := fibers L φ hφ
  exact ⟨⟨n, L, hL, hA, hfin, F.Z, F.U, F.z, F.ok, F.i, F.openImm, F.p,
    F.dominant, F.commutes⟩⟩

/-- Pulling back a morphism whose image contains an open gives a dominant
morphism if the open meets the new fiber and that fiber is irreducible. -/
theorem dominant_of_open_in_image {U Z S T : Scheme.{u}}
    (p : U ⟶ Z) (z : Z ⟶ S) (t : T ⟶ S) [IrreducibleSpace (pullback z t : Scheme.{u})]
    (V : Set Z) (hV : IsOpen V) (hp : V ⊆ Set.range p)
    (hmeet : ∃ w ∈ V, z w ∈ Set.range t) :
    IsDominant (pullback.snd p (pullback.fst z t)) := by
  obtain ⟨w, hw, hs⟩ := hmeet
  have hf : w ∈ Set.range (pullback.fst z t) := by
    rw [Scheme.Pullback.range_fst]
    exact hs
  obtain ⟨a, ha⟩ := hf
  constructor
  change Dense (Set.range (pullback.snd p (pullback.fst z t)))
  rw [Scheme.Pullback.range_snd]
  refine dense_iff_inter_open.mpr fun W hW hne => ?_
  obtain ⟨b, hb, hv⟩ := nonempty_preirreducible_inter hW
    (hV.preimage (pullback.fst z t).continuous) hne ⟨a, by
      rw [Set.mem_preimage, ha]
      exact hw⟩
  exact ⟨b, hb, hp hv⟩

private theorem open_after_base_change {Y U S T K D : Scheme.{u}}
    (f : Y ⟶ K) (s : S ⟶ K) (t : T ⟶ S) (l : T ⟶ K) (hl : l = t ≫ s)
    (i : U ⟶ pullback f s) (hi : IsOpenImmersion i)
    (a : D ⟶ U) (b : D ⟶ T) (h : IsPullback a b (i ≫ pullback.snd f s) t) :
    ∃ j : D ⟶ pullback f l, IsOpenImmersion j ∧ b = j ≫ pullback.snd f l := by
  subst l
  have bottom := IsPullback.of_right' (h₂₁ := t) (IsPullback.of_hasPullback f (t ≫ s))
    (IsPullback.of_hasPullback f s)
  refine ⟨bottom.lift (a ≫ i) b (by rw [Category.assoc, h.w]), ?_,
    (bottom.lift_snd _ _ _).symm⟩
  exact MorphismProperty.of_isPullback (P := @IsOpenImmersion)
    (IsPullback.of_bot' (v₁₂ := i) h bottom) hi

/-- A map and its open domain are specified only once, over the parameter
scheme. The nonempty open in its image gives dominance on each good fiber. -/
theorem powerMap_of_spread (n : ℕ) (d : ι → R) (hd : ∀ i, d i ≠ 0)
    {U Z : Scheme.{u}} (z : Z ⟶ Spec (CommRingCat.of R))
    (i : U ⟶ pullback (base x n ≫ β) (Spec.algebraMap k R))
    (hi : IsOpenImmersion i) (p : U ⟶ Z)
    (hc : p ≫ z = i ≫ pullback.snd (base x n ≫ β) (Spec.algebraMap k R))
    (V : Set Z) (hV : IsOpen V) (hp : V ⊆ Set.range p)
    (good : ∀ (L : Type u) [Field L] [Algebra k L] [FiniteDimensional k L] (φ : R →ₐ[k] L),
      (∀ j, φ (d j) ≠ 0) →
      let t := Spec.map (CommRingCat.ofHom φ.toRingHom)
      (∃ w ∈ V, z w ∈ Set.range t) ∧ IrreducibleSpace (pullback z t : Scheme.{u}) ∧
        target _ _ (pullback.snd z t)) :
    Nonempty (PowerMap x β target) := by
  apply powerMap_of_specialization n d hd
  intro L _ _ _ φ hφ
  let t := Spec.map (CommRingCat.ofHom φ.toRingHom)
  have ht : Spec.algebraMap k L = t ≫ Spec.algebraMap k R := by
    unfold t Spec.algebraMap
    rw [← Spec.map_comp]
    apply congrArg (fun f : CommRingCat.of k ⟶ CommRingCat.of L => Spec.map f)
    ext a
    exact (φ.commutes a).symm
  obtain ⟨hmeet, hirr, hok⟩ := good L φ hφ
  have square := (IsPullback.of_hasPullback p (pullback.fst z t)).paste_vert
    (IsPullback.of_hasPullback z t)
  rw [hc] at square
  obtain ⟨j, hj, hcomm⟩ := open_after_base_change (base x n ≫ β)
    (Spec.algebraMap k R) t (Spec.algebraMap k L) ht i hi _ _ square
  exact ⟨⟨pullback z t, pullback p (pullback.fst z t), pullback.snd z t,
    hok, j, hj, pullback.snd p (pullback.fst z t),
    dominant_of_open_in_image p z t V hV hp hmeet, hcomm⟩⟩

private theorem principal_open_inside {A : Type u} [CommRing A]
    (W : Set (PrimeSpectrum A)) (hW : IsOpen W) (hne : W.Nonempty) :
    ∃ a : A, a ≠ 0 ∧ (PrimeSpectrum.basicOpen a : Set (PrimeSpectrum A)) ⊆ W := by
  obtain ⟨w, hw⟩ := hne
  rw [PrimeSpectrum.eq_biUnion_of_isOpen hW] at hw
  obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hw
  obtain ⟨hsub, hwa⟩ := Set.mem_iUnion.mp ha
  refine ⟨a, ?_, hsub⟩
  intro he
  exact (PrimeSpectrum.mem_basicOpen a w).mp hwa (by rw [he]; exact w.asIdeal.zero_mem)

/-- An open of the parameter scheme contained in the image supplies a single
additional inequation. It can be imposed together with the original list. -/
theorem powerMap_of_open_spread (n : ℕ) (d : ι → R) (hd : ∀ i, d i ≠ 0)
    {U Z : Scheme.{u}} (z : Z ⟶ Spec (CommRingCat.of R))
    (i : U ⟶ pullback (base x n ≫ β) (Spec.algebraMap k R))
    (hi : IsOpenImmersion i) (p : U ⟶ Z)
    (hc : p ≫ z = i ≫ pullback.snd (base x n ≫ β) (Spec.algebraMap k R))
    (V : Set Z) (hV : IsOpen V) (hp : V ⊆ Set.range p)
    (W : Set (Spec (CommRingCat.of R))) (hW : IsOpen W) (hne : W.Nonempty)
    (himage : W ⊆ z '' V)
    (good : ∀ (L : Type u) [Field L] [Algebra k L] [FiniteDimensional k L] (φ : R →ₐ[k] L),
      (∀ j, φ (d j) ≠ 0) →
      let t := Spec.map (CommRingCat.ofHom φ.toRingHom)
      IrreducibleSpace (pullback z t : Scheme.{u}) ∧ target _ _ (pullback.snd z t)) :
    Nonempty (PowerMap x β target) := by
  obtain ⟨a, ha0, hsub⟩ := principal_open_inside (A := R) W hW hne
  let ds : Option ι → R := fun j => j.elim a d
  have hds : ∀ j, ds j ≠ 0 := by
    rintro (_ | j)
    · exact ha0
    · exact hd j
  apply powerMap_of_spread n ds hds z i hi p hc V hV hp
  intro L _ _ _ φ hφ
  refine ⟨?_, good L φ (fun j => hφ (some j))⟩
  let origin : PrimeSpectrum L := ⟨⊥, inferInstance⟩
  have hb : PrimeSpectrum.comap φ.toRingHom origin ∈ PrimeSpectrum.basicOpen a :=
    (PrimeSpectrum.mem_basicOpen a _).mpr (fun h => hφ none
      (Ideal.mem_bot.mp (show φ a ∈ (⊥ : Ideal L) from h)))
  obtain ⟨v, hv, e⟩ := himage (hsub hb)
  exact ⟨v, hv, origin, e.symm⟩

end Q473.CountBridge
