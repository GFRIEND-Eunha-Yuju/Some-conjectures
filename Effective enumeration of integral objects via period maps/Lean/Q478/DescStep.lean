import Q478.DescOpen
import Q478.DescGalois

namespace Q478.Desc

/-- Work in the relative topology of the node. The lifting input concerns
every geometric lift above an integral point, with its own field index. -/
theorem descentStep (G : Type*) [Group G] {X W V ι : Type*}
    [TopologicalSpace X] [MulAction G X] [TopologicalSpace W]
    [IrreducibleSpace W] [TopologicalSpace V] [Finite ι]
    (hc : ∀ a : G, Continuous (fun x : X => a • x))
    (node integral : Set X) (hn : IsClosed node)
    (hi : ∀ a : G, ∀ x ∈ integral ∩ node, a • x ∈ integral ∩ node)
    (Z rational : ι → Set W) (hz : ∀ i, IsClosed (Z i))
    (hp : ∀ i, Z i ≠ Set.univ) (hl : ∀ i, rational i ⊆ Z i)
    (g : V → W) (hg : Continuous g) (hd : DenseRange g)
    (f : V → node) (hf : IsOpenMap f)
    (lift : ∀ v, (f v).val ∈ integral → ∃ i, g v ∈ rational i) :
    ∃ smaller : Set X, smaller ⊂ node ∧ integral ∩ node ⊆ smaller ∧ IsClosed smaller := by
  obtain ⟨ho, y, hy⟩ := removal_open_nonempty Z hz hp g hg hd f hf
  obtain ⟨U, hu, he⟩ := isOpen_induced_iff.mp ho
  have hne : (node ∩ U).Nonempty := by
    rw [← he] at hy
    exact ⟨y.val, y.property, hy⟩
  have hdis : Disjoint U (integral ∩ node) := by
    refine Set.disjoint_left.mpr ?_
    intro x hx hxT
    have hmem : (⟨x, hxT.2⟩ : node) ∈ (Subtype.val : node → X) ⁻¹' U := hx
    rw [he] at hmem
    obtain ⟨v, hv, heq⟩ := hmem
    have hbase : (f v).val ∈ integral := by
      rw [heq]
      exact hxT.1
    obtain ⟨i, hi'⟩ := lift v hbase
    exact hv (Set.mem_iUnion.mpr ⟨i, hl i hi'⟩)
  obtain ⟨hclosed, hstrict, hkeep⟩ :=
    removeConjugateOpen G hc hn hu hne Set.inter_subset_right hi hdis
  exact ⟨_, hstrict, hkeep, hclosed⟩

end Q478.Desc
