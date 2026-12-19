import WholeKBase

/-! # A closed tensor chart inside the relative fibre product -/

open scoped TensorProduct
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech ZeroJoin

namespace Positive.Whole

variable {S Z₀ : Scheme.{0}} {D : Atlas S} {K U A B : Type}
  [CommRing K] [CommRing U] [CommRing A] [CommRing B] [Algebra U A] {d w k : ℕ}

/-- If the two chart coordinates agree over `S`, their lift to the fibre product is a
closed immersion. Only the comparison map needs to be separated, not the base `S`. -/
theorem chartK_relative_closed (T : Chart D U A B d w k)
    (i : Z₀ ⟶ Sp (K ⊗[ℤ] U)) [IsClosedImmersion i] (b : Sp K ⟶ S) :
    let π := i ≫ Sp.map (algebraMap K (K ⊗[ℤ] U))
    let α := i ≫ Sp.map (Algebra.TensorProduct.includeRight :
      U →ₐ[ℤ] K ⊗[ℤ] U).toRingHom ≫ T.u.inv
    ∀ h : π ≫ b = α ≫ D.p, IsClosedImmersion (pullback.lift π α h) := by
  intro π α h
  have sq := Sp.pb_tensor ℤ K U
  let g := sq.lift (pullback.fst b D.p) (pullback.snd b D.p ≫ T.u.hom)
    (specZIsTerminal.hom_ext ..)
  have hg : Mono g := by
    constructor
    intro W x y e
    apply pullback.hom_ext
    · simpa only [Category.assoc, g, sq.lift_fst] using
        congrArg (fun l ↦ l ≫ Sp.map (algebraMap K (K ⊗[ℤ] U))) e
    · apply (cancel_mono T.u.hom).mp
      simpa only [Category.assoc, g, sq.lift_snd] using
        congrArg (fun l ↦ l ≫ Sp.map (Algebra.TensorProduct.includeRight :
          U →ₐ[ℤ] K ⊗[ℤ] U).toRingHom) e
  have eq : pullback.lift π α h ≫ g = i := by
    apply sq.hom_ext
    · simp only [Category.assoc, g, sq.lift_fst, pullback.lift_fst, π]
    · simp only [Category.assoc, g, sq.lift_snd, pullback.lift_snd_assoc, α,
        Iso.inv_hom_id, Category.comp_id]
  have : IsClosedImmersion (pullback.lift π α h ≫ g) := by rw [eq]; infer_instance
  exact IsClosedImmersion.of_comp _ g

#print axioms chartK_relative_closed

end Positive.Whole
