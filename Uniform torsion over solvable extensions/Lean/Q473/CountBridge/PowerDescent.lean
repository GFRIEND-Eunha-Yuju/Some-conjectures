import Q473.CountBridge.GenericIntegral
import Q473.CountBridge.GeneralType
import Q473.CountBridge.SchemeHeightStandard
import Q473.CountBridge.PowerFinite
import Q473.CountBridge.Spread
import Q473.CountBridge.Splitting

/-! # The geometric generic fibre, complex dominance and arithmetic descent

The complex input contains no charts and no assertions about rational
points. The spreading hypothesis is formulated for a single source of
finite type and is independent of the fibre-power construction.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace Q473.CountBridge

variable {k : Type} [Field k] {D : Scheme.{0}}

/-- A dominant map on an open after the chosen embedding into the complex numbers. -/
def ComplexMap [Algebra k ℂ] (δ : D ⟶ ptSpec k) : Prop :=
  ∃ (U Z : Scheme.{0}) (z : Z ⟶ ptSpec ℂ)
    (i : U ⟶ pullback δ (Spec.algebraMap k ℂ)) (p : U ⟶ Z),
    IsOpenImmersion i ∧ IsDominant p ∧
    p ≫ z = i ≫ pullback.snd δ (Spec.algebraMap k ℂ) ∧ SmoothGeneralType z

/-- The general-type hypothesis is imposed on the actual geometric generic
fibre. A projective resolution of the target can be used in the conclusion. -/
def AbramovichInput (k : Type) [Field k] : Prop :=
  ∀ (X B : Scheme.{0}) (x : X ⟶ B) (β : B ⟶ ptSpec k),
    IsAffine X → IsAffine B → Smooth β → GeometricallyIrreducible β →
    ∀ [IsIntegral B] (e : ℕ), 0 < e → SmoothOfRelativeDimension e x →
    GeometricallyIrreducible x → GeneralType (pullback.snd x (geometricGenericPoint B)) →
    ∃ n : ℕ, ∃ _ : Algebra k ℂ, ComplexMap (base x n ≫ β)

/-- At this stage the model and its charts are only needed over finite
extensions of the given field. -/
def ArithmeticFiber {L : Type} [Field L] [NumberField L] {Z : Scheme.{0}}
    (z : Z ⟶ ptSpec L) : Prop :=
  ∃ _ : IsIntegral Z, SmoothGeneralType z ∧ StandardProjectiveData z

structure RelativeMap [NumberField k] (δ : D ⟶ ptSpec k) where
  R : Type
  [ring : CommRing R]
  [domain : IsDomain R]
  [alg : Algebra k R]
  [finiteType : Algebra.FiniteType k R]
  U : Scheme.{0}
  Z : Scheme.{0}
  z : Z ⟶ Spec (CommRingCat.of R)
  i : U ⟶ pullback δ (Spec.algebraMap k R)
  openImm : IsOpenImmersion i
  p : U ⟶ Z
  commutes : p ≫ z = i ≫ pullback.snd δ (Spec.algebraMap k R)
  V : Set Z
  openImage : IsOpen V
  image : V ⊆ Set.range p
  W : Set (Spec (CommRingCat.of R))
  openBase : IsOpen W
  nonempty : W.Nonempty
  meets : W ⊆ z '' V
  a : R
  ne : a ≠ 0
  fibers : ∀ (L : Type) [Field L] [Algebra k L] [FiniteDimensional k L]
    (φ : R →ₐ[k] L), φ a ≠ 0 →
    letI : NumberField L := NumberField.of_module_finite k L
    ArithmeticFiber (pullback.snd z (Spec.map (CommRingCat.ofHom φ.toRingHom)))

/-- Spreading and choosing a smooth projective model, for an arbitrary
separated source of finite type admitting a complex dominant map. -/
def SpreadInput (k : Type) [Field k] [NumberField k] : Prop :=
  ∀ (D : Scheme.{0}) (δ : D ⟶ ptSpec k), LocallyOfFiniteType δ → QuasiCompact δ →
    IsSeparated δ → ∀ [Algebra k ℂ], ComplexMap δ → Nonempty (RelativeMap δ)

theorem RelativeMap.powerMap [NumberField k] {X B : Scheme.{0}}
    {x : X ⟶ B} {β : B ⟶ ptSpec k} {n : ℕ}
    (M : RelativeMap (base x n ≫ β)) :
    Nonempty (PowerMap x β schemeHeightTarget) := by
  let := M.ring
  let := M.domain
  let := M.alg
  let := M.finiteType
  apply powerMap_of_open_spread n (fun _ : Unit => M.a) (fun _ => M.ne) M.z M.i
    M.openImm M.p M.commutes M.V M.openImage M.image M.W M.openBase M.nonempty M.meets
  intro L _ _ _ φ hφ
  let : NumberField L := NumberField.of_module_finite k L
  obtain ⟨hint, hg, hp⟩ := M.fibers L φ (hφ ())
  exact ⟨inferInstance, schemeHeight_of_generalType _ hg hp⟩

theorem fiberPowerInput_of_geometry [NumberField k]
    (ab : AbramovichInput k) (sp : SpreadInput k) :
    FiberPowerInput k generalTypeTest schemeHeightTarget := by
  intro X B x β hx hb hs hi e he hr hg h
  let : IsIntegral B := genericBase_integral β
  have F := genericFiber_properties x β e he h
  have hgt : GeneralType (pullback.snd x (geometricGenericPoint B)) :=
    F.eligible F.integral F.locallyFiniteType F.quasiCompact F.separated F.positive
  obtain ⟨n, alg, hcomplex⟩ := ab X B x β hx hb hs hi e he hr hg hgt
  have : Smooth x := SmoothOfRelativeDimension.smooth e x
  obtain ⟨M⟩ := sp _ (base x n ≫ β) inferInstance inferInstance inferInstance hcomplex
  exact M.powerMap

end Q473.CountBridge
