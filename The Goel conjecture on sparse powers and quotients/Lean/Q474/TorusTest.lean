import Q474.TorusIntegral

open AlgebraicGeometry CategoryTheory Filter TopologicalSpace
open OAI.NumberTheory.Transcendence.Arith AddMonoidAlgebra
namespace Q474.Geometry
open scoped NumberField Classical
variable {K α : Type} [Field K] [NumberField K] [Fintype α] {T : Scheme.{0}} [IsAffine T]
local instance groundNumberTest : NumberField (ground K) := NumberField.of_module_finite K _

def orbitTest (p : Sp (AddMonoidAlgebra K (Option α → ℤ)) ⟶ T)
    (g : α → K) (hg : ∀ i, g i ≠ 0) (v : FinPlace (ground K)) (z : T.pt (ground K)) : Prop :=
  ∃ m : ℕ, 0 < m ∧ v.valuation (ground K) (m : ground K) = 1 ∧
    z = (p.pt (torusOrbit g hg m)).map (algebraMap K (ground K))

theorem pull_section {R : Type} [CommRing R] (p : Sp R ⟶ T) (b : Γ(T, ⊤)) :
    ∃ a : R, ∀ {L : Type} [Field L] (w : (Sp R).pt L),
      (T.isoSpec.hom.pt (p.pt w)).toRingHom b = w.toRingHom a := by
  obtain ⟨a,ha⟩ := Sp.global.surjective (p.appTop b)
  refine ⟨a,?_⟩
  intro L _ w
  change (T.toSpecΓ.pt (p.pt w)).toRingHom b = _
  rw [← Scheme.Hom.eval_spCoord, Scheme.pt.eval_pt, ← Sp.eval_raw]
  apply congrArg w.eval
  funext x
  erw [Scheme.Hom.rawMap_apply, Scheme.Hom.spCoord_toSpecΓ,
    Scheme.Hom.mapOs_germOs, ← ha, Sp.raw_eq_germ]
  rfl

set_option maxHeartbeats 1600000 in
theorem orbitTest_local (p : Sp (AddMonoidAlgebra K (Option α → ℤ)) ⟶ T)
    (g : α → K) (hg : ∀ i, g i ≠ 0) (b : Γ(T, ⊤)) :
    ∀ᶠ v in cofinite, ∀ z, orbitTest p g hg v z →
      v.valuation (ground K) ((T.isoSpec.hom.pt z).toRingHom b) ≤ 1 := by
  obtain ⟨a,ha⟩ := pull_section p b
  filter_upwards [torus_local g hg a] with v hv z hz
  obtain ⟨m,hm,hu,rfl⟩ := hz
  rw [← Scheme.pt.pt_map, ha]
  exact hv m hm hu

omit [IsAffine T] in
theorem orbitTest_bound (p : Sp (AddMonoidAlgebra K (Option α → ℤ)) ⟶ T) [IsDominant p]
    (g : α → K) (hg : ∀ i, g i ≠ 0)
    (hind : ∀ a : α → ℤ, a ≠ 0 → Function.Injective (fun m : ℕ => (∏ i, g i ^ a i) ^ m))
    (E : Set T) (hE : IsClosed E) (hn : E ≠ Set.univ) :
    ∃ b : ℕ, ∀ m, b < m → (p.pt (torusOrbit g hg m)).support ∉ E := by
  have hp : p ⁻¹' E ≠ Set.univ := by
    intro h
    apply hn
    apply Set.eq_univ_of_forall
    intro x
    have hr : Set.range p ⊆ E := by
      rintro _ ⟨y,rfl⟩
      change y ∈ p ⁻¹' E
      rw [h]
      trivial
    exact closure_minimal hr hE (p.denseRange x)
  obtain ⟨b,hb⟩ := torus_exception_bound g hg hind _ (hE.preimage p.continuous) hp
  refine ⟨b, fun m hm he => hm.not_ge (hb m ?_)⟩
  rwa [Scheme.pt.support_pt] at he

end Q474.Geometry
