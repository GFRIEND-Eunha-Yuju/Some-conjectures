import Q473.CountBridge.SchemeHeightFrames
import Q473.HeightBridge.ChartDomain

/-!
# From ordinary local coordinates to units with logarithmic differentials

Each coordinate can be translated by zero or one to be a unit at the
chosen point. The same translations work throughout a smaller open.
Separability of the ground number field identifies relative and absolute
differentials on every stalk.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Module Q473.Height

namespace Q473.CountBridge

set_option backward.isDefEq.respectTransparency.types false

variable {k : Type} [Field k] {X : Scheme.{0}}

/-- The action of the base field on a stalk is pullback of scalars
followed by the germ homomorphism. -/
def stalkBaseAlgebra (z : X ⟶ Spec (CommRingCat.of k)) (x : X) :
    Algebra k (X.presheaf.stalk x) :=
  (SchemePoints.sectionScalar z ⊤ ≫ X.presheaf.germ ⊤ x trivial).hom.toAlgebra

/-- The ordinary differential basis provided by local étale coordinates
on a smooth scheme of pure relative dimension n + 1. -/
def EtaleCoordinateDifferentials (z : X ⟶ Spec (CommRingCat.of k)) (n : ℕ) : Prop :=
  ∀ p : X, ∃ U : X.Opens, p ∈ U ∧ ∃ a : Fin (n + 1) → Γ(X, U),
    ∀ x (hx : x ∈ U),
      letI := stalkBaseAlgebra z x
      ∃ B : Basis (Fin (n + 1)) (X.presheaf.stalk x) Ω[X.presheaf.stalk x⁄k],
        ∀ i, B i = KaehlerDifferential.D k (X.presheaf.stalk x) (X.presheaf.germ U x hx (a i))

section Ring

variable (k S : Type) [Field k] [NumberField k] [CommRing S]
    [Algebra k S] [Algebra ℚ S] [IsScalarTower ℚ k S]

private theorem stalk_projection_bijective :
    Function.Bijective (KaehlerDifferential.map ℚ k S S) := by
  have := Algebra.FormallyUnramified.of_isSeparable ℚ k
  refine ⟨?_, KaehlerDifferential.map_surjective ℚ k S⟩
  rw [← LinearMap.ker_eq_bot, ← KaehlerDifferential.range_mapBaseChange]
  apply eq_bot_iff.mpr
  rintro _ ⟨w, rfl⟩
  rw [Subsingleton.elim w 0, map_zero]
  exact Submodule.zero_mem _

/-- Multiply a basis of ordinary derivatives by the inverses of the
corresponding units, after passing to absolute differentials. -/
theorem stalk_absolute_dlog_basis {J : Type} (u : J → Sˣ)
    (B : Basis J S Ω[S⁄k]) (hB : ∀ i, B i = KaehlerDifferential.D k S (u i : S)) :
    ∃ C : Basis J S Ω[S⁄ℚ], ∀ i, C i =
      (↑((u i)⁻¹) : S) • KaehlerDifferential.D ℚ S (u i : S) := by
  let e := LinearEquiv.ofBijective (KaehlerDifferential.map ℚ k S S)
    (stalk_projection_bijective k S)
  refine ⟨(B.map e.symm).unitsSMul (fun i => (u i)⁻¹), fun i => ?_⟩
  rw [Basis.unitsSMul_apply, Units.smul_def, Basis.map_apply]
  congr 1
  apply e.injective
  rw [LinearEquiv.apply_symm_apply, hB]
  change _ = KaehlerDifferential.map ℚ k S S (KaehlerDifferential.D ℚ S (u i : S))
  rw [KaehlerDifferential.map_D]
  rfl

end Ring

private theorem translate_at_point (U : X.Opens) (p : X) (hp : p ∈ U) (a : Γ(X, U)) :
    ∃ b : Γ(X, U), (b = a ∨ b = 1 + a) ∧ p ∈ X.basicOpen b := by
  let germ := (X.presheaf.germ U p hp).hom
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self (-(germ a)) with h | h
  · refine ⟨a, .inl rfl, (X.mem_basicOpen a p hp).mpr ?_⟩
    change IsUnit (germ a)
    simpa using h
  · refine ⟨1 + a, .inr rfl, (X.mem_basicOpen (1 + a) p hp).mpr ?_⟩
    change IsUnit (germ (1 + a))
    rw [map_add, map_one]
    simpa only [sub_neg_eq_add] using h

variable [NumberField k] [IsIntegral X]

set_option maxHeartbeats 600000 in
/-- One common tuple of rational functions is a logarithmic frame
throughout the smaller open, including at nonclosed points. -/
theorem stalkDlog_of_etale_coordinates (z : X ⟶ Spec (CommRingCat.of k)) (n : ℕ)
    (h : EtaleCoordinateDifferentials z n) :
    ∀ p : X, ∃ U : X.Opens, p ∈ U ∧ ∃ f : Fin (n + 1) → X.functionField,
      ∀ x ∈ U, StalkDlogAt X x f := by
  intro p
  obtain ⟨U, hp, a, hb⟩ := h p
  let _ : Nonempty U := ⟨⟨p, hp⟩⟩
  choose b hshift hunit using fun i => translate_at_point U p hp (a i)
  let V : X.Opens := ⟨(U : Set X) ∩ ⋂ i, (X.basicOpen (b i) : Set X),
    U.isOpen.inter (isOpen_iInter_of_finite fun i => (X.basicOpen (b i)).isOpen)⟩
  refine ⟨V, ⟨hp, Set.mem_iInter.mpr hunit⟩,
    fun i => X.germToFunctionField U (b i), ?_⟩
  intro x hx
  have hxU : x ∈ U := hx.1
  letI := stalkBaseAlgebra z x
  letI : Algebra ℚ (X.presheaf.stalk x) :=
    ((algebraMap k (X.presheaf.stalk x)).comp (algebraMap ℚ k)).toAlgebra
  letI : IsScalarTower ℚ k (X.presheaf.stalk x) := IsScalarTower.of_algebraMap_eq' rfl
  let germ := (X.presheaf.germ U x hxU).hom
  have hinv (i : Fin (n + 1)) :
      ∃ u : (X.presheaf.stalk x)ˣ, (u : X.presheaf.stalk x) = germ (b i) :=
    (X.mem_basicOpen (b i) x hxU).mp (Set.mem_iInter.mp hx.2 i)
  choose u hu using hinv
  obtain ⟨B, hB⟩ := hb x hxU
  have hBu (i : Fin (n + 1)) :
      B i = KaehlerDifferential.D k (X.presheaf.stalk x) (u i : X.presheaf.stalk x) := by
    rw [hu]
    rcases hshift i with hi | hi
    · rw [hi]; exact hB i
    · rw [hi, map_add, map_one, map_add, Derivation.map_one_eq_zero, zero_add]
      exact hB i
  obtain ⟨C, hC⟩ := stalk_absolute_dlog_basis k (X.presheaf.stalk x) u B hBu
  refine ⟨inferInstance, u, C, fun i => ?_, hC⟩
  rw [hu]
  exact X.algebraMap_germ_eq_germToFunctionField hxU (b i)

end Q473.CountBridge
