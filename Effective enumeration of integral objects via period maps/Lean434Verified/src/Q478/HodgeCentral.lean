import Mathlib

namespace Q478.Hodge

variable {G E : Type*} [Group G] [MulAction G E]

/-- The commutation equations on the underlying maps of endomorphisms. -/
def commutesWith (H : Set G) (T : E → E) : Prop :=
  ∀ h ∈ H, ∀ x, T (h • x) = h • T x

def conjugateMap (g : G) (T : E → E) (x : E) : E :=
  g • T (g⁻¹ • x)

variable {H K : Set G} {T : E → E}

theorem conjugateMap_mem (g : G) (h : ∀ k ∈ K, g⁻¹ * k * g ∈ H)
    (hT : commutesWith H T) : commutesWith K (conjugateMap g T) := by
  intro k hk x
  have e := congrArg (fun y : E => g • y)
    (hT _ (h k hk) (g⁻¹ • x))
  simpa only [conjugateMap, mul_smul, smul_inv_smul] using e

theorem conjugateMap_eq {g f : G} (h : f⁻¹ * g ∈ H)
    (hT : commutesWith H T) : conjugateMap g T = conjugateMap f T := by
  funext x
  have e := congrArg (fun y : E => f • y) (hT _ h (g⁻¹ • x))
  simpa only [conjugateMap, mul_smul, smul_inv_smul] using e.symm

theorem conjugateMap_inverse (g : G) (T : E → E) :
    conjugateMap g⁻¹ (conjugateMap g T) = T := by
  funext x
  simp [conjugateMap]

def centralTransport (g : G) (h : ∀ k ∈ K, g⁻¹ * k * g ∈ H)
    (h' : ∀ k ∈ H, g * k * g⁻¹ ∈ K) :
    {T : E → E // commutesWith H T} ≃ {T : E → E // commutesWith K T} where
  toFun T := ⟨_, conjugateMap_mem g h T.property⟩
  invFun T := ⟨_, conjugateMap_mem g⁻¹ (by simpa only [inv_inv] using h') T.property⟩
  left_inv T := Subtype.ext (conjugateMap_inverse g T.val)
  right_inv T := Subtype.ext (by
    change conjugateMap g (conjugateMap g⁻¹ T.val) = T.val
    simpa only [inv_inv] using conjugateMap_inverse g⁻¹ T.val)

section Linear

variable {R V : Type*} [Ring R] [AddCommGroup V] [Module R V]
  [DistribMulAction G V] [SMulCommClass G R V]

/-- For a linear group action the same transport restricts to linear endomorphisms. -/
def conjugateLinear (g : G) (T : V →ₗ[R] V) : V →ₗ[R] V where
  toFun := conjugateMap g T
  map_add' x y := by simp only [conjugateMap, smul_add, map_add]
  map_smul' r x := by
    change g • T (g⁻¹ • (r • x)) = r • (g • T (g⁻¹ • x))
    rw [smul_comm g⁻¹ r, map_smul, smul_comm g r]

def linearCentralTransport (g : G) (h : ∀ k ∈ K, g⁻¹ * k * g ∈ H)
    (h' : ∀ k ∈ H, g * k * g⁻¹ ∈ K) :
    {T : V →ₗ[R] V // commutesWith H T} ≃
    {T : V →ₗ[R] V // commutesWith K T} where
  toFun T := ⟨conjugateLinear g T.val, conjugateMap_mem g h T.property⟩
  invFun T := ⟨conjugateLinear g⁻¹ T.val,
    conjugateMap_mem g⁻¹ (by simpa only [inv_inv] using h') T.property⟩
  left_inv T := by
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    exact congrFun (conjugateMap_inverse g (T.val : V → V)) x
  right_inv T := by
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    change conjugateMap g (conjugateMap g⁻¹ T.val) x = T.val x
    simp [conjugateMap]

end Linear

end Q478.Hodge
