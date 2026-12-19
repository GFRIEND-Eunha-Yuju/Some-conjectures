import TestWall58Support

/-! For a reduced jump the quotient is annihilated by sections vanishing at
all changed components, not merely supported on the corresponding closed set. -/
noncomputable section
namespace Q478.Wall58
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.ModSh OAI.RelativeDenominators
open OAI.RelativeDenominators.EffectiveBase Q478.Vanish57 Q478.Discrepancy56 Filter Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 7500
set_option synthInstance.maxHeartbeats 650000
variable (V : ComplexVariety) (hn : V.IsNormal) (D C : WeilDivisor V.scheme)

lemma mul_mem (s : Γ(V.scheme, ⊤)) (hs : s ≠ 0)
    (h : ∀ E : PrimeDivisor V.scheme, D E ≤ C E + V.scheme.ord (V.scheme.germToFunctionField ⊤ s) E.1)
    (x : V.scheme) (f : V.scheme.functionField) (hf : f ∈ divSub V hn D x) :
    V.scheme.germToFunctionField ⊤ s * f ∈ divSub V hn C x := by
  have ha := (map_ne_zero_iff _ (V.scheme.germToFunctionField_injective _)).mpr hs
  rw [mem_stalk_iff] at hf ⊢
  filter_upwards [hf] with y hy
  by_cases hz : f = 0
  · exact Or.inl (by rw [hz,mul_zero])
  right
  intro E he
  have ho := hy.resolve_left hz E he
  rw [V.scheme.ord_mul ha hz]
  have := h E
  omega

lemma annihilate (h : ∀ E, C E ≤ D E) (s : Γ(V.scheme, ⊤))
    (hd : ∀ E : PrimeDivisor V.scheme, D E ≤ C E + 1)
    (hs : ∀ E : PrimeDivisor V.scheme, D E ≠ C E → E.1 ∉ V.scheme.basicOpen s)
    (x : V.scheme) (a : wall V hn D C h x) : V.scheme.germOs ⊤ x trivial s • a = 0 := by
  by_cases hz : s = 0
  · rw [hz, map_zero, zero_smul]
  have ho (E : PrimeDivisor V.scheme) :
      D E ≤ C E + V.scheme.ord (V.scheme.germToFunctionField ⊤ s) E.1 := by
    have hp := ord_nonneg_of_section V.scheme ⊤ s hz E.1 trivial
    by_cases he : D E = C E
    · omega
    have hne := mt (ord_eq_zero_iff_basicOpen hn s hz E).mp (hs E he)
    have := hd E
    omega
  obtain ⟨g,rfl⟩ := (exact_wall V hn D C h).surj x a
  rw [← map_smul]
  apply ((exact_wall V hn D C h).exact x _).mpr
  let f : V.scheme.functionField := g.val
  have hm := mul_mem V hn D C s hz ho x f g.property
  have e : (V.scheme.presheaf.germ ⊤ x trivial s) • f =
      V.scheme.germToFunctionField ⊤ s * f := by
    rw [Algebra.smul_def, V.scheme.algebraMap_germ_eq_germToFunctionField (show x ∈ (⊤ : V.scheme.Opens) from trivial) s]
  rw [← e] at hm
  exact ⟨⟨_, hm⟩,rfl⟩

/-- Every member of the actual affine point ideal kills every stalk. -/
theorem point_annihilates (h : ∀ E, C E ≤ D E) {X : Scheme.{0}} (π : V.scheme ⟶ X) (b : X)
    (hd : ∀ E : PrimeDivisor V.scheme, D E = C E ∨ (D E = C E + 1 ∧ π E.1 = b))
    (s : Γ(X, ⊤)) (hs : s ∈ (X.toSpecΓ b).asIdeal) (x : V.scheme) (a : wall V hn D C h x) :
    V.scheme.germOs ⊤ x trivial (π.appTop s) • a = 0 := by
  refine annihilate V hn D C h _ (fun E ↦ by have := hd E; omega) ?_ x a
  intro E he ha
  rw [← Scheme.preimage_basicOpen_top] at ha
  exact (toSpec_mem s b).mp hs ((hd E |>.resolve_left he).2 ▸ (show π E.1 ∈ X.basicOpen s from ha))

#print axioms mul_mem
#print axioms annihilate
#print axioms point_annihilates
end Q478.Wall58
