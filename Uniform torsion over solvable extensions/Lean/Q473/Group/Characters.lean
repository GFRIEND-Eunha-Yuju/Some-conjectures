import Mathlib

/-!
# The kernel of conjugation modulo the center

When the centralizer of `N` equals the center of `G`, commutators distinguish
the cosets of the center in the kernel. A faithful scalar character of the
center gives the sharp relative index bound by Dedekind independence.
-/

namespace Q473.GroupTheory

open scoped commutatorElement IsMulCommutative

variable {G : Type*} [Group G]

/-- The preimage of the centralizer of the image of `N` in the central quotient.
For normal `N` this is the kernel of the conjugation action on that image. -/
def centralActionKernel (N : Subgroup G) : Subgroup G :=
  (Subgroup.centralizer
    (N.map (QuotientGroup.mk' (Subgroup.center G)) : Set (G ⧸ Subgroup.center G))).comap
      (QuotientGroup.mk' (Subgroup.center G))

theorem mem_centralActionKernel_iff {N : Subgroup G} {k : G} :
    k ∈ centralActionKernel N ↔ ∀ n ∈ N, ⁅k, n⁆ ∈ Subgroup.center G := by
  rw [centralActionKernel, Subgroup.mem_comap,
    Subgroup.mem_centralizer_iff_commutator_eq_one']
  constructor
  · intro h n hn
    have he := h (QuotientGroup.mk' (Subgroup.center G) n) ⟨n, hn, rfl⟩
    rwa [← map_commutatorElement, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at he
  · rintro h _ ⟨n, hn, rfl⟩
    rw [← map_commutatorElement, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
    exact h n hn

theorem center_le_centralActionKernel (N : Subgroup G) :
    Subgroup.center G ≤ centralActionKernel N := by
  intro k hk
  refine mem_centralActionKernel_iff.mpr fun n _ => ?_
  rw [commutatorElement_eq_one_iff_mul_comm.mpr ((Subgroup.mem_center_iff.mp hk n).symm)]
  exact (Subgroup.center G).one_mem

private def commutatorOnSubgroup (N : Subgroup G) (k : centralActionKernel N) :
    N →* Subgroup.center G where
  toFun n := ⟨⁅(k : G), (n : G)⁆, mem_centralActionKernel_iff.mp k.property n n.property⟩
  map_one' := Subtype.ext (commutatorElement_one_right (k : G))
  map_mul' n m := by
    apply Subtype.ext
    change ⁅(k : G), (n : G) * (m : G)⁆ = ⁅(k : G), (n : G)⁆ * ⁅(k : G), (m : G)⁆
    have hm := mem_centralActionKernel_iff.mp k.property m m.property
    rw [commutatorElement_mul_right_eq_mul_conj, mul_assoc _ (n : G),
      Subgroup.mem_center_iff.mp hm (n : G), ← mul_assoc, mul_inv_cancel_right]

/-- A kernel element gives a central character of the image of `N`. -/
def centralCommutatorCharacter (N : Subgroup G) (k : centralActionKernel N) :
    (N ⧸ (Subgroup.center G).subgroupOf N) →* Subgroup.center G :=
  QuotientGroup.lift _ (commutatorOnSubgroup N k) (by
    intro n hn
    apply MonoidHom.mem_ker.mpr
    apply Subtype.ext
    exact commutatorElement_eq_one_iff_mul_comm.mpr
      (Subgroup.mem_center_iff.mp (show (n : G) ∈ Subgroup.center G from hn) k))

/-- Commutators are multiplicative also in the kernel variable. -/
def centralCommutatorHom (N : Subgroup G) :
    centralActionKernel N →* ((N ⧸ (Subgroup.center G).subgroupOf N) →* Subgroup.center G) where
  toFun := centralCommutatorCharacter N
  map_one' := by
    apply QuotientGroup.monoidHom_ext
    apply MonoidHom.ext
    intro n
    apply Subtype.ext
    exact commutatorElement_one_left (n : G)
  map_mul' k l := by
    apply QuotientGroup.monoidHom_ext
    apply MonoidHom.ext
    intro n
    apply Subtype.ext
    change ⁅(k : G) * (l : G), (n : G)⁆ = ⁅(k : G), (n : G)⁆ * ⁅(l : G), (n : G)⁆
    have hl := mem_centralActionKernel_iff.mp l.property n n.property
    have hk := mem_centralActionKernel_iff.mp k.property n n.property
    rw [commutatorElement_mul_left_eq_conj_mul, Subgroup.mem_center_iff.mp hl (k : G),
      mul_inv_cancel_right, Subgroup.mem_center_iff.mp hk]

theorem centralCommutatorHom_apply (N : Subgroup G) (k : centralActionKernel N) (n : N) :
    (centralCommutatorHom N k (QuotientGroup.mk n) : G) = ⁅(k : G), (n : G)⁆ := rfl

theorem centralCommutatorHom_ker (N : Subgroup G) :
    (centralCommutatorHom N).ker =
      (Subgroup.centralizer (N : Set G)).subgroupOf (centralActionKernel N) := by
  apply Subgroup.ext
  intro k
  rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf,
    Subgroup.mem_centralizer_iff_commutator_eq_one']
  constructor
  · intro h n hn
    let x : N := ⟨n, hn⟩
    exact congrArg (fun z : Subgroup.center G => (z : G))
      (DFunLike.congr_fun h (QuotientGroup.mk x))
  · intro h
    apply QuotientGroup.monoidHom_ext
    apply MonoidHom.ext
    intro n
    apply Subtype.ext
    exact h n n.property

/-- Dedekind independence bounds the number of distinct characters obtained
from a group homomorphism. No splitting-field hypothesis is needed. -/
theorem index_ker_le_card_of_characters {A B Z : Type*} [Group A] [Group B] [CommGroup Z]
    [Finite A] [Finite B] (φ : A →* (B →* Z)) {F : Type*} [Field F]
    (χ : Z →* F) (hχ : Function.Injective χ) :
    φ.ker.index ≤ Nat.card B := by
  classical
  letI := Fintype.ofFinite B
  letI := Fintype.ofFinite (A ⧸ φ.ker)
  have hinj : Function.Injective (fun a : A ⧸ φ.ker => χ.comp (QuotientGroup.kerLift φ a)) := by
    intro a b h
    apply QuotientGroup.kerLift_injective φ
    exact MonoidHom.ext fun x => hχ (DFunLike.congr_fun h x)
  have h := ((linearIndependent_monoidHom B F).comp _ hinj).fintype_card_le_finrank
  simpa only [Subgroup.index_eq_card, Nat.card_eq_fintype_card, Module.finrank_pi] using h

/-- The scalar case in Section 5. If `N` contains the center, the right side
is exactly the order of `N / Z(G)`. -/
theorem centralActionKernel_relIndex_le (N : Subgroup G) [Finite G]
    (hN : Subgroup.centralizer (N : Set G) = Subgroup.center G)
    {F : Type*} [Field F] (χ : Subgroup.center G →* F) (hχ : Function.Injective χ) :
    (Subgroup.center G).relIndex (centralActionKernel N) ≤ (Subgroup.center G).relIndex N := by
  have h := index_ker_le_card_of_characters (centralCommutatorHom N) χ hχ
  rw [centralCommutatorHom_ker, hN] at h
  exact h

end Q473.GroupTheory
