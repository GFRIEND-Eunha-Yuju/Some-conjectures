import EtaleHomCard

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace Q478.External

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

theorem arrow_card_of_pullback {R A Ω : Type} [CommRing R] [CommRing A] [Algebra R A]
    [Field Ω] [Algebra R Ω] {n : ℕ} (e : Fin n → A)
    (he : Submodule.span R (Set.range e) = ⊤)
    {X Y : Scheme.{0}} {f : X ⟶ Y} {i : Spec (CommRingCat.of R) ⟶ Y}
    {j : Spec (CommRingCat.of A) ⟶ X}
    (sq : IsPullback j (Spec.map (CommRingCat.ofHom (algebraMap R A))) f i)
    {ι : Type*} (x : ι → (Spec (CommRingCat.of Ω) ⟶ X)) (hi : Function.Injective x)
    (hx : ∀ t, x t ≫ f = Spec.map (CommRingCat.ofHom (algebraMap R Ω)) ≫ i) :
    Finite ι ∧ Nat.card ι ≤ n := by
  let p := Spec.map (CommRingCat.ofHom (algebraMap R Ω))
  let l := fun t => sq.lift (x t) p (hx t)
  have hc (t : ι) : CommRingCat.ofHom (algebraMap R A) ≫ Spec.preimage (l t) =
      CommRingCat.ofHom (algebraMap R Ω) := by
    have h := congrArg Spec.preimage (sq.lift_snd (x t) p (hx t))
    simpa only [l, p, Spec.preimage_comp, Spec.preimage_map] using h
  let g : ι → (A →ₐ[R] Ω) := fun t =>
    { (Spec.preimage (l t)).hom with
      commutes' := fun r => congrArg (fun k : CommRingCat.of R ⟶ CommRingCat.of Ω => k.hom r) (hc t) }
  have hg : Function.Injective g := by
    intro t u h
    have hl : l t = l u := by
      apply Spec.preimage_injective
      ext a
      exact DFunLike.congr_fun h a
    apply hi
    exact (sq.lift_fst (x t) p (hx t)).symm.trans
      ((congrArg (fun k => k ≫ j) hl).trans (sq.lift_fst (x u) p (hx u)))
  obtain ⟨hf, hb⟩ := algHom_card_of_span (Ω := Ω) e he
  exact ⟨Finite.of_injective g hg, (Nat.card_le_card_of_injective g hg).trans hb⟩

#print axioms arrow_card_of_pullback
end Q478.External
