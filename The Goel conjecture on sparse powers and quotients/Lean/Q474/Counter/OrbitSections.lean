import Q474.Counter.RawPair
import Q474.Counter.TimeHeight

/-! The same affine sections as in the contact bound, evaluated over the
field of definition of the lift of an orbit point. -/

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence.Arith
open scoped Classical

namespace Q474.Counter
variable {K α : Type} [Field K] [NumberField K] [Fintype α]
    {T : Scheme.{0}} {n : ℕ}

theorem laurent_orbit_sections [IsAffine T]
    (π : T ⟶ Sp K) (f : Option α → T.Rawˣ) (hf : ∀ i x, T.RegAt x (f i).val)
    (S : Fin n → Finset (Option α → ℤ)) (c : Fin n → (Option α → ℤ) → K)
    {Z : Fin n → Scheme.{0}} (j : ∀ i, Z i ⟶ T) [∀ i, IsClosedImmersion (j i)]
    (he : ∀ i x, (j i).ker.stalk x = Ideal.span
      {(∑ u ∈ S i, π.spCoord (c i u) * (Geometry.sectionCharacter f u).val) x}) :
    ∃ a : Fin n → Γ(T, ⊤),
      (∀ (F : Type) [Field F] (z : T.pt F) (i : Fin n), z.support ∈ Set.range (j i) →
        (T.isoSpec.hom.pt z).toRingHom (a i) = 0) ∧
      ∀ (L : Type) [Field L] (e : K →+* L) (x : T.pt K),
        π.pt x = Sp.pt (RingHom.id K) → ∀ i,
        (T.isoSpec.hom.pt (x.map e)).toRingHom (a i) =
          ∑ u : ↥(S i), e (c i u.val) * e (x.eval (Geometry.sectionCharacter f u.val).val) := by
  obtain ⟨a,ha,hz⟩ := laurent_sections π f hf S c j he
  refine ⟨a,hz,?_⟩
  intro L _ e x hx i
  rw [ha L, Scheme.pt.pt_map, hx, Sp.pt_map, Sp.toRingHom_pt]
  simp only [RingHom.comp_apply, RingHom.id_apply, Geometry.sectionCharacter_value,
    Scheme.pt.eval_map, map_prod, map_zpow₀]
  exact (Finset.sum_attach (S i) (fun u =>
    e (c i u) * ∏ t, e (x.eval (f t).val) ^ u t)).symm

theorem mapped_orbit_monomial {L : Type} [Field L] (e : K →+* L)
    (f : Option α → T.Rawˣ) (g : α → K) (m : ℕ) (hm : 0 < m) (x : T.pt K)
    (ht : x.eval (f none).val = m) (hg : ∀ i, x.eval (f (some i)).val = g i ^ m)
    (w : Option α → ℤ) :
    e (x.eval (Geometry.sectionCharacter f w).val) =
      (m : L) ^ w none * e (∏ j, g j ^ w (some j)) ^ m := by
  rw [orbit_monomial f g m hm x ht hg, map_mul, map_zpow₀, map_natCast, map_pow]

end Q474.Counter
