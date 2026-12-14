import Q474.Geometry.UnitCharacter
import OAI.NumberTheory.Vojta.Geometry.Logarithmic.Boundary

/-! The equations of the Laurent hyperplanes as global sections on the
affine source. The stalk equalities also identify their zero loci. -/

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Vojta.Geometry
open scoped Classical

namespace Q474.Counter
variable {T : Scheme.{0}} [IsAffine T] {n : ℕ}

theorem section_of_raw (s : T.Raw) (h : ∀ x, T.RegAt x s) :
    ∃ a : Γ(T, ⊤), ∀ (F : Type) [Field F] (z : T.pt F),
      (T.isoSpec.hom.pt z).toRingHom a = z.eval s := by
  have h' : T.RegOn (⊤ : T.Opens) s := fun x _ => h x
  obtain ⟨a, ha⟩ := Scheme.RegOn.exists_section (X := T) (U := ⊤) h'
  refine ⟨a, ?_⟩
  intro F _ z
  change (T.toSpecΓ.pt z).toRingHom a = _
  rw [← Scheme.Hom.eval_spCoord]
  apply congrArg z.eval
  funext x
  rw [Scheme.Hom.spCoord_toSpecΓ]
  exact ha x trivial

theorem sections_of_stalk_equations {Z : Fin n → Scheme.{0}}
    (j : ∀ i, Z i ⟶ T) [∀ i, IsClosedImmersion (j i)]
    (s : Fin n → T.Raw) (h : ∀ i x, T.RegAt x (s i))
    (he : ∀ i x, (j i).ker.stalk x = Ideal.span {s i x}) :
    ∃ a : Fin n → Γ(T, ⊤),
      (∀ (F : Type) [Field F] (z : T.pt F) (i : Fin n),
        (T.isoSpec.hom.pt z).toRingHom (a i) = z.eval (s i)) ∧
      (∀ (F : Type) [Field F] (z : T.pt F) (i : Fin n), z.support ∈ Set.range (j i) →
        (T.isoSpec.hom.pt z).toRingHom (a i) = 0) := by
  choose a ha using fun i => section_of_raw (s i) (h i)
  refine ⟨a, fun F _ z i => ha i F z, ?_⟩
  intro F _ z i hz
  have hi : z.support ∈ (j i).ker.support :=
    (j i).support_ker.ge (subset_closure hz)
  rw [Scheme.IdealSheafData.mem_support_iff_stalk_ne_top, he i, Ne,
    Ideal.span_singleton_eq_top] at hi
  rw [ha i F z, Scheme.pt.eval_def, ← not_ne_iff, ← isUnit_iff_ne_zero, isUnit_map_iff]
  exact hi

theorem laurent_sections {k α : Type} [Field k] [Fintype α]
    (π : T ⟶ Sp k) (f : α → T.Rawˣ) (hf : ∀ i x, T.RegAt x (f i).val)
    (S : Fin n → Finset (α → ℤ)) (c : Fin n → (α → ℤ) → k)
    {Z : Fin n → Scheme.{0}} (j : ∀ i, Z i ⟶ T) [∀ i, IsClosedImmersion (j i)]
    (he : ∀ i x, (j i).ker.stalk x = Ideal.span
      {(∑ u ∈ S i, π.spCoord (c i u) * (Geometry.sectionCharacter f u).val) x}) :
    ∃ a : Fin n → Γ(T, ⊤),
      (∀ (F : Type) [Field F] (z : T.pt F) (i : Fin n),
        (T.isoSpec.hom.pt z).toRingHom (a i) =
          ∑ u ∈ S i, (π.pt z).toRingHom (c i u) * ∏ t, z.eval (f t).val ^ u t) ∧
      (∀ (F : Type) [Field F] (z : T.pt F) (i : Fin n), z.support ∈ Set.range (j i) →
        (T.isoSpec.hom.pt z).toRingHom (a i) = 0) := by
  let s := fun i => ∑ u ∈ S i, π.spCoord (c i u) * (Geometry.sectionCharacter f u).val
  have h (i : Fin n) (x : T) : T.RegAt x (s i) := by
    change s i ∈ T.regAtSubring x
    exact sum_mem fun u _ => (π.regAt_spCoord (c i u) x).mul
      (Geometry.sectionCharacter_reg f hf u x)
  obtain ⟨a,ha,hz⟩ := sections_of_stalk_equations j s h he
  refine ⟨a,?_,hz⟩
  intro F _ z i
  rw [ha F z i]
  simp only [s, map_sum, map_mul, Scheme.Hom.eval_spCoord, Geometry.sectionCharacter_value]

end Q474.Counter
