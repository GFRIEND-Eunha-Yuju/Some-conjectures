import IntAutRestrict
import ArrowPlace

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Arith.Local
open NumberField

namespace Q478.External

set_option synthInstance.maxSize 1900
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 350000
set_option backward.isDefEq.respectTransparency false

variable (K E : IntermediateField ℚ ℂ) [NumberField K] [NumberField E]
    [Algebra K E] [IsGalois K E] (hi : ∀ x : K, (algebraMap K E x : ℂ) = (x : ℂ))
    {p : ℕ} [Fact p.Prime] (ι : qbar →+* Qpbar p)

include hi in
theorem int_local_exists (g : localInertia K ι) :
    ∃ σ : Gal(E/K), ∀ x : E, inclQbar E (σ x) = resQ ι g.val (inclQbar E x) := by
  apply int_restrict_exists E
  intro x
  apply (mem_GK K).mp ((mem_localGal K ι).mp g.property.2)
  change (algebraMap K E x : ℂ) ∈ K
  rw [hi]
  exact x.property

noncomputable def intLocalRestrict : localInertia K ι →* Gal(E/K) := by
  let f := fun g => Classical.choose (int_local_exists K E hi ι g)
  have hf (g : localInertia K ι) (x : E) : inclQbar E (f g x) = resQ ι g.val (inclQbar E x) :=
    Classical.choose_spec (int_local_exists K E hi ι g) x
  refine { toFun := f, map_one' := ?_, map_mul' := ?_ }
  · apply AlgEquiv.ext
    intro x
    apply (IntermediateField.inclusion (nf_le_qbar E)).injective
    change inclQbar E (f 1 x) = inclQbar E x
    rw [hf, Subgroup.coe_one, map_one]
    rfl
  · intro g h
    apply AlgEquiv.ext
    intro x
    apply (IntermediateField.inclusion (nf_le_qbar E)).injective
    change inclQbar E (f (g*h) x) = inclQbar E (f g (f h x))
    rw [hf, hf, hf, Subgroup.coe_mul, map_mul]
    rfl

theorem intLocalRestrict_apply (g : localInertia K ι) (x : E) :
    inclQbar E (intLocalRestrict K E hi ι g x) = resQ ι g.val (inclQbar E x) :=
  Classical.choose_spec (int_local_exists K E hi ι g) x

theorem intLocalRestrict_ker :
    (intLocalRestrict K E hi ι).ker = (localInertia E ι).subgroupOf (localInertia K ι) := by
  ext g
  change intLocalRestrict K E hi ι g = 1 ↔ g.val ∈ localInertia E ι
  constructor
  · intro he
    refine ⟨g.property.1, (mem_localGal E ι).mpr ((mem_GK E).mpr ?_)⟩
    intro x hx
    let y : E := ⟨x.val, hx⟩
    change resQ ι g.val (inclQbar E y) = inclQbar E y
    rw [← intLocalRestrict_apply K E hi ι g y, he]
    rfl
  · intro h
    apply AlgEquiv.ext
    intro x
    apply (IntermediateField.inclusion (nf_le_qbar E)).injective
    change inclQbar E (intLocalRestrict K E hi ι g x) = inclQbar E x
    rw [intLocalRestrict_apply]
    exact (mem_GK E).mp ((mem_localGal E ι).mp h.2) _ x.property

#print axioms intLocalRestrict_apply
#print axioms intLocalRestrict_ker
end Q478.External

