import OAI.NumberTheory.Transcendence.Deep.PBC.Integral

open CategoryTheory

namespace Bridge434

universe u

theorem integral_ring {R K : Type u} [CommRing R] [CommRing K] [Algebra R K]
    [IsIntegrallyClosedIn R K] {B : CommRingCat.{u}}
    (i : CommRingCat.of R ⟶ B) (a : B ⟶ CommRingCat.of K)
    (hi : i.hom.IsIntegral) (h : i ≫ a = CommRingCat.ofHom (algebraMap R K)) :
    ∃ g : B ⟶ CommRingCat.of R, g ≫ CommRingCat.ofHom (algebraMap R K) = a ∧
      i ≫ g = 𝟙 _ := by
  have hc : a.hom.comp i.hom = algebraMap R K :=
    congrArg (fun f : CommRingCat.of R ⟶ CommRingCat.of K => f.hom) h
  have he : ∀ x : B, ∃ y : R, algebraMap R K y = a.hom x := by
    intro x
    apply IsIntegrallyClosedIn.isIntegral_iff.mp
    have hx := (hi x).map a.hom
    rw [hc] at hx
    exact hx
  choose f hf using he
  have hinj := IsIntegralClosure.algebraMap_injective R R K
  let g : B →+* R :=
    { toFun := f
      map_zero' := hinj (by rw [hf, map_zero, map_zero])
      map_one' := hinj (by rw [hf, map_one, map_one])
      map_add' := fun x y => hinj (by rw [hf, map_add, map_add, hf, hf])
      map_mul' := fun x y => hinj (by rw [hf, map_mul, map_mul, hf, hf]) }
  refine ⟨CommRingCat.ofHom g, ?_, ?_⟩
  · ext x
    exact hf x
  · ext x
    apply hinj
    exact (hf (i.hom x)).trans (DFunLike.congr_fun hc x)

end Bridge434
