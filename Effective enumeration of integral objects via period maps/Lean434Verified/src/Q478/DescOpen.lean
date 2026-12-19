import Mathlib.Topology.Irreducible
import Mathlib.Topology.Maps.Basic
import Mathlib.Data.Fintype.EquivFin

/-! Topological part of descent.tex, Removing an open. The geometric
dominance and openness statements enter as properties of the two maps. -/

namespace Q478.Desc

variable {ι W V D : Type*} [TopologicalSpace W] [TopologicalSpace V]
  [TopologicalSpace D]

theorem exceptional_compl_open_nonempty [Finite ι] [IrreducibleSpace W]
    (Z : ι → Set W) (hc : ∀ i, IsClosed (Z i)) (hp : ∀ i, Z i ≠ Set.univ) :
    IsOpen (⋃ i, Z i)ᶜ ∧ ((⋃ i, Z i)ᶜ).Nonempty := by
  classical
  let _ := Fintype.ofFinite ι
  have aux (s : Finset ι) :
      IsOpen {x | ∀ i ∈ s, x ∉ Z i} ∧ {x | ∀ i ∈ s, x ∉ Z i}.Nonempty := by
    induction s using Finset.induction_on with
    | empty =>
      simp
    | @insert i s _ ih =>
      have hne : ((Z i)ᶜ).Nonempty := by
        by_contra h
        apply hp i
        exact Set.eq_univ_of_forall fun x => by
          by_contra hx
          exact h ⟨x, hx⟩
      have heq : {x | ∀ j ∈ insert i s, x ∉ Z j} =
          (Z i)ᶜ ∩ {x | ∀ j ∈ s, x ∉ Z j} := by
        ext x
        simp
      rw [heq]
      exact ⟨(hc i).isOpen_compl.inter ih.1,
        by
          have h := PreirreducibleSpace.isPreirreducible_univ _ _
            (hc i).isOpen_compl ih.1
          simp only [Set.univ_inter] at h
          exact h hne ih.2⟩
  have heq : (⋃ i, Z i)ᶜ = {x | ∀ i ∈ (Finset.univ : Finset ι), x ∉ Z i} := by
    ext x
    simp
  rw [heq]
  exact aux Finset.univ

theorem dominant_preimage_open_nonempty (g : V → W) (hg : Continuous g)
    (hd : DenseRange g) {U : Set W} (ho : IsOpen U) (hn : U.Nonempty) :
    IsOpen (g ⁻¹' U) ∧ (g ⁻¹' U).Nonempty :=
  ⟨ho.preimage hg, hd.exists_mem_open ho hn⟩

theorem open_image_nonempty (f : V → D) (hf : IsOpenMap f)
    {U : Set V} (ho : IsOpen U) (hn : U.Nonempty) :
    IsOpen (f '' U) ∧ (f '' U).Nonempty :=
  ⟨hf U ho, hn.image f⟩

theorem removal_open_nonempty [Finite ι] [IrreducibleSpace W]
    (Z : ι → Set W) (hc : ∀ i, IsClosed (Z i)) (hp : ∀ i, Z i ≠ Set.univ)
    (g : V → W) (hg : Continuous g) (hd : DenseRange g)
    (f : V → D) (hf : IsOpenMap f) :
    IsOpen (f '' (g ⁻¹' (⋃ i, Z i)ᶜ)) ∧ (f '' (g ⁻¹' (⋃ i, Z i)ᶜ)).Nonempty := by
  obtain ⟨ho, hn⟩ := exceptional_compl_open_nonempty Z hc hp
  obtain ⟨hgo, hgn⟩ := dominant_preimage_open_nonempty g hg hd ho hn
  exact open_image_nonempty f hf hgo hgn

end Q478.Desc
