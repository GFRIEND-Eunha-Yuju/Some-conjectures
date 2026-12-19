import OAI.NumberTheory.EffectiveVojta.ProjectivePatches
import OAI.NumberTheory.Transcendence.Geo.Point.Density
import OAI.NumberTheory.Transcendence.Geo.Point.LocalYoneda

open AlgebraicGeometry CategoryTheory Limits
namespace Positive.Relative
noncomputable section
set_option maxHeartbeats 4500000
set_option backward.isDefEq.respectTransparency false

variable {E ι : Type} [CommRing E] {Y Z : Scheme.{0}} {π : Z ⟶ Sp E}
  (c : AChart π) (p : Y ⟶ Z) (j : Y ⟶ PSpace ι) (i : ι)

def ratio (k : ι) : Y.Raw :=
  j.rawMap ((PSpace ι).rawOf _ (PSpace.ratio i k))

def coords : c.I ⊕ ι → Y.Raw :=
  Sum.elim (fun k => p.rawMap (c.z k)) (ratio j i)

lemma reads_ratio {R : Type} [CommRing R] (x : Y.pt R)
    (h : PSpace.InChart (j.pt x) i) (k : ι) :
    x.Reads (ratio j i k) (PSpace.normVec i (j.pt x) k) := by
  rw [ratio, ← Scheme.pt.reads_pt_iff, h.normVec_def]
  exact (j.pt x).rawMap_rawOf_appLE _ h _

variable [IsClosedImmersion (prod.lift p j)]

lemma descends (hc : c.U = ⊤) :
    AChart.Descends (p ≫ π) (coords c p j i) (j ⁻¹ᵁ PSpace.chart i) := by
  intro C D _ _ f hf r u x hx
  obtain ⟨s, _, hs⟩ := c.lift f hf r (u ∘ Sum.inl) (p.pt x)
    { mem := fun t => by rw [hc]; trivial
      base := by rw [← Scheme.pt.pt_comp]; exact hx.base
      reads := fun k => (x.reads_pt_iff ..).mpr (hx.reads (Sum.inl k)) }
  have h : PSpace.InChart (j.pt x) i := fun t _ => hx.mem t
  let y := PSpace.ofChart i (fun k => u (Sum.inr k))
  have hy : y.map f = j.pt x := by
    dsimp only [y]
    rw [PSpace.map_ofChart]
    refine Eq.trans ?_ h.ofChart_normVec
    congr 1
    funext k
    exact (hx.reads (Sum.inr k)).unique (reads_ratio j i x h k)
  let g := prod.lift s.hom y.hom
  have : IsSchemeTheoreticallyDominant (Sp.map f) := dense_specMap _ hf
  have he : Sp.map f ≫ g = x.hom ≫ prod.lift p j := by
    apply prod.hom_ext <;> simp only [g, Category.assoc, prod.lift_fst, prod.lift_snd]
    · exact congrArg Scheme.pt.hom hs
    · exact congrArg Scheme.pt.hom hy
  obtain ⟨a, ha⟩ := IsSchemeTheoreticallyDominant.exists_lift _ _ _ _ he
  have haj : a ≫ j = y.hom := by
    simpa only [g, Category.assoc, prod.lift_snd] using ha =≫ prod.snd
  refine ⟨⟨a⟩, fun t => ?_, ?_⟩
  · change (a ≫ j) t ∈ PSpace.chart i
    rw [haj]
    have hy' : PSpace.InChart y i := PSpace.inChart_ofChart ..
    exact hy' trivial
  · apply Scheme.pt.ext
    change Sp.map f ≫ a = x.hom
    rw [← cancel_mono (prod.lift p j), Category.assoc, ha, he]

include p in
lemma affine [IsAffine Z] : IsAffineOpen (j ⁻¹ᵁ PSpace.chart i) := by
  have h := (PSpace.isAffineOpen_relChart Z i).preimage (prod.lift p j)
  change IsAffineOpen ((prod.lift p j ≫ prod.snd) ⁻¹ᵁ PSpace.chart i) at h
  rwa [prod.lift_snd] at h

lemma regular (hc : c.U = ⊤) (k : c.I ⊕ ι) :
    Y.RegOn (j ⁻¹ᵁ PSpace.chart i) (coords c p j i k) := by
  cases k with
  | inl k => exact fun t _ => (c.reg k (p t) (by rw [hc]; trivial)).map _ _
  | inr k => exact ((PSpace ι).regOn_rawOf _ (PSpace.ratio i k)).map j

open scoped Classical in
def chart [IsAffine Z] [Fintype ι] (hc : c.U = ⊤) : AChart (p ≫ π) where
  U := j ⁻¹ᵁ PSpace.chart i
  aff := affine p j i
  I := c.I ⊕ ι
  z := coords c p j i
  reg := regular c p j i hc
  gen := AChart.gen_of_descends _ (affine p j i) _ (regular c p j i hc)
    (descends c p j i hc)

end
end Positive.Relative

