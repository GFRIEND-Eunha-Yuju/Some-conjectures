import TestOrbit49

/-! # Symmetrisation by distinct local ideals

Taking the set of translates (rather than a multiset indexed by arrows)
allows arbitrary stabilisers. Removing the distinguished factor before
patching gives divisibility of ideal sheaves, not just an inclusion. -/
open AlgebraicGeometry CategoryTheory Limits Set Topology TopologicalSpace Filter
open AlgebraicGeometry.Scheme.IdealSheafData OAI.NumberTheory.Transcendence
namespace Positive.Whole.IsolatedCentre
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
variable {X Y : Scheme.{0}} {E : Set X}

abbrev Thick {R : Type} [CommRing R] [IsLocalRing R] (I : Ideal R) :=
  ∃ n : ℕ, IsLocalRing.maximalIdeal R ^ n ≤ I

variable {R S : Type} [CommRing R] [CommRing S]

theorem thick_product [IsLocalRing R] (s : Finset (Ideal R)) (h : ∀ i ∈ s, Thick i) :
    Thick (∏ i ∈ s, i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨m,hm⟩ := h a (Finset.mem_insert_self ..)
    obtain ⟨n,hn⟩ := ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)
    exact ⟨m+n, by rw [pow_add,Finset.prod_insert ha]; exact Ideal.mul_mono hm hn⟩

theorem map_product (f : R →+* S) (s : Finset (Ideal R)) :
    (∏ i ∈ s, i).map f = ∏ i ∈ s, i.map f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty,Ideal.one_eq_top,Ideal.map_top]
  | @insert a s ha ih => rw [Finset.prod_insert ha,Ideal.map_mul,ih,Finset.prod_insert ha]

theorem map_product_image (f : R →+* S) (s : Set (Ideal R)) (hs : s.Finite)
    (hf : Function.Injective (Ideal.map f)) :
    (∏ i ∈ hs.toFinset, i).map f = ∏ i ∈ (hs.image (Ideal.map f)).toFinset, i := by
  classical
  rw [map_product,hs.toFinset_image,Finset.prod_image hf.injOn]

abbrev Families (X : Scheme.{0}) := ∀ x : X, Set (Ideal (X.Os x))

def pullSet (f : Y ⟶ X) (F : Families X) : Families Y :=
  fun y ↦ Ideal.map (f.mapOs y) '' F (f y)

theorem patch_product (I : X.IdealSheafData) (he : E.Finite) (hc : ∀ x ∈ E, IsClosed {x})
    (F : Families X) (hf : ∀ x, (F x).Finite) (hi : ∀ x, I.stalk x ∈ F x)
    (ht : ∀ x ∉ E, F x ⊆ {⊤}) (hp : ∀ x ∈ E, ∀ J ∈ F x, Thick J) :
    ∃ K : X.IdealSheafData, I ∣ K ∧ (∀ x ∉ E, K.stalk x = ⊤) ∧
      ∀ x, K.stalk x = ∏ i ∈ (hf x).toFinset, i := by
  classical
  let G : IdealFamily X := fun x ↦ ∏ i ∈ (hf x).toFinset.erase (I.stalk x), i
  have ht' : ∀ x ∉ E, G x = ⊤ := by
    intro x hx
    rw [← Ideal.one_eq_top]
    apply Finset.prod_eq_one
    intro i hi
    rw [Ideal.one_eq_top]
    exact ht x hx ((hf x).mem_toFinset.mp (Finset.mem_erase.mp hi).2)
  have hp' : ∀ x ∈ E, Thick (G x) := fun x hx ↦
    thick_product _ fun i hi ↦ hp x hx i ((hf x).mem_toFinset.mp (Finset.mem_erase.mp hi).2)
  obtain ⟨J,hJ⟩ := patch G he hc ht' hp'
  refine ⟨I * J, dvd_mul_right _ _, ?_, ?_⟩
  · intro x hx
    have hx' : I.stalk x = ⊤ := ht x hx (hi x)
    rw [stalk_mul,hJ,ht' x hx,hx',← Ideal.one_eq_top,one_mul]
  · intro x
    rw [stalk_mul,hJ]
    exact Finset.mul_prod_erase _ (fun i ↦ i) ((hf x).mem_toFinset.mpr (hi x))

theorem product_invariant (s t : Y ⟶ X) (F : Families X) (hf : ∀ x, (F x).Finite)
    (hs : ∀ y, Function.Injective (Ideal.map (s.mapOs y)))
    (ht : ∀ y, Function.Injective (Ideal.map (t.mapOs y)))
    (e : pullSet s F = pullSet t F) (K : X.IdealSheafData)
    (hK : ∀ x, K.stalk x = ∏ i ∈ (hf x).toFinset, i) : K.comap s = K.comap t := by
  apply ext_stalk
  intro y
  rw [stalk_comap,stalk_comap,hK,hK,map_product_image _ _ _ (hs y),map_product_image _ _ _ (ht y)]
  exact congrArg (fun u : Finset (Ideal (Y.Os y)) ↦ ∏ i ∈ u, i)
    (Set.Finite.toFinset_inj.mpr (congrFun e y))

#print axioms patch_product
#print axioms product_invariant
end
end Positive.Whole.IsolatedCentre
