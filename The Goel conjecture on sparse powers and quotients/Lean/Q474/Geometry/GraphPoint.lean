import Q474.Geometry.GraphModel
import OAI.NumberTheory.Transcendence.Geo.Point.Section

/-! Pull the two exceptional sets and the zero locus of the comparison
section back to the original torus. All points off their common closed
exception lift over the original field with the prescribed coordinates. -/

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence LineBundle
open OAI.NumberTheory.Vojta.Geometry

namespace Q474.Geometry

variable {K ι : Type} [Field K] {X T : Scheme.{0}}

private theorem generic_avoids [IsIntegral X] {Z : Set X}
    (hc : IsClosed Z) (hn : Z ≠ Set.univ) : genericPoint X ∉ Z := by
  intro h
  exact hn (Set.eq_univ_of_forall fun x => (genericPoint_specializes x).mem_closed hc h)

theorem graph_point_lift {π : X ⟶ Sp K} {e : T ⟶ X} {U : T.Opens}
    {u : U.toScheme ⟶ Sp K} {M : Resolution.Model u} [IsIntegral M.Y]
    {p : M.Y ⟶ X} (hr : M.Resolves (U.ι ≫ e) π p)
    {β : ι → Type} {φ : ∀ i, T ⟶ PSpace (β i)} {Φ : ∀ i, M.Y ⟶ PSpace (β i)}
    (hφ : ∀ i, M.j ≫ Φ i = U.ι ≫ φ i) {a : ∀ i, β i → T.Raw}
    (ha : ∀ i, PSpace.HasCoords (φ i) (a i))
    {A D : Set M.Y} (hA : SNC (p ≫ π) A) (hD : SNC (p ≫ π) D)
    {Z W : Set M.Y} (hz : IsClosed Z) (hz' : Z ≠ Set.univ)
    (hw : IsClosed W) (hw' : W ≠ Set.univ)
    {L : M.Y.Line} {s : M.Y.Raw} (hs : L.Reg s) (hs' : M.Y.atGen s ≠ 0) :
    ∃ F : Set T, IsClosed F ∧ F ≠ Set.univ ∧
      ∀ {k : Type} [Field k] (x : T.pt k), x.support ∉ F →
        ∃ y : M.Y.pt k, p.pt y = e.pt x ∧ (p ≫ π).pt y = (e ≫ π).pt x ∧
          y.support ∉ Z ∧ y.support ∉ W ∧ y.support ∉ A ∧ y.support ∉ D ∧
          y.eval s ≠ 0 ∧ ∀ i, ∃ c : k, c ≠ 0 ∧
            ∀ j, c * y.eval ((Φ i).rawMap (PSpace.X j)) = x.eval (a i j) := by
  let G : Set M.Y := Zᶜ ∩ Wᶜ ∩ Aᶜ ∩ Dᶜ ∩ (M.Y.unitOpen s : Set M.Y)
  have ho : IsOpen G := (((hz.isOpen_compl.inter hw.isOpen_compl).inter
    hA.isClosed.isOpen_compl).inter hD.isClosed.isOpen_compl).inter (M.Y.unitOpen s).isOpen
  have hg : genericPoint M.Y ∈ G :=
    ⟨⟨⟨⟨generic_avoids hz hz', generic_avoids hw hw'⟩,
        generic_off hA.nc.isClosed hA.nc.isCartier⟩,
        generic_off hD.nc.isClosed hD.nc.isCartier⟩,
        hs.mem_unitOpen.mpr (show IsUnit (M.Y.atGen s) from isUnit_iff_ne_zero.mpr hs')⟩
  have hdom : IsDominant M.j := ⟨M.dense⟩
  obtain ⟨v, hv⟩ := M.j.denseRange.exists_mem_open ho ⟨_, hg⟩
  refine ⟨(U.ι '' (M.j ⁻¹' G))ᶜ,
    (U.ι.isOpenMap _ (ho.preimage M.j.continuous)).isClosed_compl,
    Set.nonempty_compl.mp ⟨U.ι v, fun h => h ⟨v, hv, rfl⟩⟩, ?_⟩
  intro k _ x hx
  obtain ⟨r, hr', he⟩ := Set.notMem_compl_iff.mp hx
  obtain ⟨z, rfl⟩ := (Scheme.pt.mem_range_pt_iff U.ι x).mpr ⟨r, he⟩
  rw [Scheme.pt.support_pt] at he
  have hm : (M.j.pt z).support ∈ G := by
    rw [Scheme.pt.support_pt, ← U.ι.isOpenEmbedding.injective he]
    exact hr'
  have hp : p.pt (M.j.pt z) = e.pt (U.ι.pt z) := by
    rw [← Scheme.pt.pt_comp, hr.comm, Scheme.pt.pt_comp]
  obtain ⟨⟨⟨⟨hyz, hyw⟩, hya⟩, hyd⟩, hys⟩ := hm
  refine ⟨M.j.pt z, hp, ?_, hyz, hyw, hya, hyd, ?_, ?_⟩
  · rw [Scheme.pt.pt_comp, Scheme.pt.pt_comp, hp]
  · exact ((hs.mem_unitOpen.mp hys).map (M.j.pt z).evalOs).ne_zero
  · intro i
    refine ⟨(U.ι.pt z).eval (ha i).unit.val,
      ((ha i).unit.isUnit.map (U.ι.pt z).eval).ne_zero, ?_⟩
    intro j
    have hp' : (Φ i).pt (M.j.pt z) = (φ i).pt (U.ι.pt z) := by
      rw [← Scheme.pt.pt_comp, hφ, Scheme.pt.pt_comp]
    rw [← Scheme.pt.eval_pt (Φ i), hp', Scheme.pt.eval_pt (φ i), ← map_mul,
      (ha i).unit_mul]

end Q474.Geometry
