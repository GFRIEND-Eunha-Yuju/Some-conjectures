import Q473.Height.Counting

/-! # A uniform bound on the fibres of a finite morphism

On an affine base the same finite family of module generators works over
every field-valued base point. Restriction to these generators preserves
the linear independence of the distinct algebra homomorphisms.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q473.Height

namespace Q473.CountBridge

universe u

theorem pointBound_of_generators {R A k : Type u} [CommRing R] [CommRing A]
    [Field k] [Algebra R A] [Algebra R k] {d : ℕ} (s : Fin d → A)
    (hs : Submodule.span R (Set.range s) = ⊤) : PointBound (A →ₐ[R] k) d := by
  let evaluate : (A →ₗ[R] k) →ₗ[k] (Fin d → k) :=
    { toFun := fun f i => f (s i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hinj : Function.Injective evaluate := by
    intro f g h
    exact LinearMap.ext_on_range hs (fun i => congrFun h i)
  intro n p hp
  have independent := (linearIndependent_algHom_toLinearMap R A k).comp p hp
  have bound := (independent.map' evaluate (LinearMap.ker_eq_bot.mpr hinj)).fintype_card_le_finrank
  simpa using bound

theorem finite_ring_fibre_bound {R A : Type u} [CommRing R] [CommRing A]
    (f : R →+* A) (hf : f.Finite) :
    ∃ d : ℕ, ∀ (k : Type u) [Field k] (b : R →+* k),
      PointBound {a : A →+* k // a.comp f = b} d := by
  let : Algebra R A := f.toAlgebra
  let : Module.Finite R A := hf
  obtain ⟨d, s, hs⟩ := Module.Finite.exists_fin (R := R) (M := A)
  refine ⟨d, ?_⟩
  intro k _ b
  let : Algebra R k := b.toAlgebra
  let lift : {a : A →+* k // a.comp f = b} → (A →ₐ[R] k) :=
    fun a => { a.val with commutes' := fun x => DFunLike.congr_fun a.property x }
  apply (pointBound_of_generators (k := k) s hs).of_injective lift
  intro a a' h
  apply Subtype.ext
  exact congrArg (fun g : A →ₐ[R] k => g.toRingHom) h

/-- A finite morphism over an affine base has uniformly bounded fibres
    on points over all fields in the given universe. -/
theorem finite_affine_fibre_bound {W B : Scheme.{u}} [IsAffine B]
    (w : W ⟶ B) [AlgebraicGeometry.IsFinite w] :
    ∃ d : ℕ, ∀ (k : Type u) [Field k] (b : Spec (CommRingCat.of k) ⟶ B),
      PointBound {a : Spec (CommRingCat.of k) ⟶ W // a ≫ w = b} d := by
  let : IsAffine W := isAffine_of_isAffineHom w
  have hw : w.appTop.hom.Finite := w.finite_app ⊤ (isAffineOpen_top B)
  obtain ⟨d, hd⟩ := finite_ring_fibre_bound w.appTop.hom hw
  refine ⟨d, ?_⟩
  intro k _ b
  let e := Scheme.ΓSpecIso (CommRingCat.of k)
  apply (hd k (b.appTop ≫ e.hom).hom).of_injective
    (fun a => ⟨(a.val.appTop ≫ e.hom).hom, by
      change (w.appTop ≫ a.val.appTop ≫ e.hom).hom = (b.appTop ≫ e.hom).hom
      rw [← Category.assoc, ← Scheme.Hom.comp_appTop, a.property]⟩)
  intro a a' h
  apply Subtype.ext
  apply ext_of_isAffine
  apply (cancel_mono e.hom).mp
  apply CommRingCat.hom_ext
  exact congrArg Subtype.val h

/-- Quasi-compactness allows one to use the maximum over a finite affine cover. -/
theorem finite_fibre_bound {W B : Scheme.{u}} [CompactSpace B]
    (w : W ⟶ B) [AlgebraicGeometry.IsFinite w] :
    ∃ d : ℕ, ∀ (k : Type u) [Field k] (b : Spec (CommRingCat.of k) ⟶ B),
      PointBound {a : Spec (CommRingCat.of k) ⟶ W // a ≫ w = b} d := by
  classical
  let U := B.affineCover.finiteSubcover
  let : Fintype U.I₀ := Fintype.ofFinite _
  choose d hd using fun i : U.I₀ => finite_affine_fibre_bound (pullback.snd w (U.f i))
  refine ⟨Finset.univ.sup d, ?_⟩
  intro k _ b
  let x := Classical.arbitrary (Spec (CommRingCat.of k))
  obtain ⟨i, hi⟩ : ∃ i, b x ∈ Set.range (U.f i) := ⟨_, U.covers (b x)⟩
  have hr : Set.range b ⊆ Set.range (U.f i) := by
    rintro _ ⟨z, rfl⟩
    have hz : z = x := (specOrderIsoPrimeSpectrum (CommRingCat.of k)).injective
      (Subsingleton.elim (α := PrimeSpectrum k) _ _)
    rwa [hz]
  let c := IsOpenImmersion.lift (U.f i) b hr
  have hc : c ≫ U.f i = b := IsOpenImmersion.lift_fac _ _ _
  apply PointBound.mono _ (Finset.le_sup (f := d) (Finset.mem_univ i))
  apply (hd i k c).of_injective
    (fun a => ⟨pullback.lift a.val c (a.property.trans hc.symm), pullback.lift_snd _ _ _⟩)
  intro a a' h
  apply Subtype.ext
  have eq := congrArg (fun z => z ≫ pullback.fst w (U.f i)) (congrArg Subtype.val h)
  simpa only [pullback.lift_fst] using eq

end Q473.CountBridge
