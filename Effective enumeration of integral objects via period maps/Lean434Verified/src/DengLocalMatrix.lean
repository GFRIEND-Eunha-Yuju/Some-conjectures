import DengLogColumns
import DengWeightStalk

/-! # Gluing local columns across a normal crossings divisor

Regular columns in a frame give a sheaf morphism. To check their compatibility
on two charts it suffices to test the complex fibres *off* the divisor. In
particular no compatibility of a chosen extension along a crossing is needed.
The target need only be locally free; there is no global constant-rank
assumption on either bundle. -/
noncomputable section
open Filter Topology AlgebraicGeometry CategoryTheory Module
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Vojta.Geometry
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 6000
set_option synthInstance.maxHeartbeats 350000
set_option backward.isDefEq.respectTransparency false
namespace Positive.Active.Deng.AlgebraicBlocks
open BlockRead
variable {Y : SchFT ℂ} {D : Set Y.X} {U : Set Y.ratPt} {x : Y.ratPt}
  {F G : ModSh.{0,0,0} (HolSheaf Y.ratPt)}
local notation "𝓐" => HolSheaf Y.ratPt

namespace LocalMatrix

/-- Taking the residue of a regular coefficient at all nearby interior
points determines its analytic germ, even at a crossing. -/
theorem coeff_zero (hD : SNC Y.π D) {a : (HolSheaf Y.ratPt).Raw}
    (ha : (HolSheaf Y.ratPt).RegAt x a)
    (he : ∀ᶠ z in 𝓝 x, z.val.support ∉ D → fibreEval z (a z) = 0) : a x = 0 := by
  have hv := HolSheaf.regAt_values ha
  have hr : (a x : HolOs x).rep =ᶠ[𝓝 x] fun y => fibreEval y (a y) :=
    (holGerm_eq_iff (HolOs.holAt_rep _) hv.1).mp ((HolOs.holGerm_rep _).trans hv.2.symm)
  apply punctureHom_injective hD isOpen_univ (Set.mem_univ x)
  rw [map_zero, ← Germ.coe_zero]
  apply Germ.coe_eq.mpr
  have ht := (punct_nhds D x).comp (punctOn_val D x Set.univ)
  filter_upwards [ht.eventually hr, ht.eventually he] with p hp h
  exact hp.trans (h p.val.property)

/-- A regular expansion at one stalk supplies regular coordinates near it. -/
theorem expand {ι : Type} [Fintype ι] {s : G.Raw} {v : ι → G.Raw}
    (hs : G.RegAt x s) (hv : ∀ j, G.RegAt x (v j))
    (b : Basis ι (𝓐 x) (G x)) (hb : ∀ j, b j = v j x) :
    ∃ a : ι → (HolSheaf Y.ratPt).Raw, (∀ j, (HolSheaf Y.ratPt).RegAt x (a j)) ∧
      ∀ᶠ z in 𝓝 x, ∑ j, a j z • v j z = s z := by
  choose a ha ea using fun j => (HolSheaf Y.ratPt).exists_regAt (b.repr (s x) j)
  refine ⟨a,ha,?_⟩
  have h := G.regAt_sum (I := Finset.univ) (s := fun j => a j • v j)
    (fun j _ => (ha j).smul (hv j))
  have e : (∑ j, a j • v j) x = s x := by
    simpa only [Finset.sum_apply, Pi.smul_apply', ea, ← hb] using b.sum_repr (s x)
  filter_upwards [h.eventuallyEq hs e] with z hz
  simpa only [Finset.sum_apply, Pi.smul_apply'] using hz

def proj {ι : Type} (b : Basis ι (𝓐 x) (G x)) (j : ι) : G x →ₛₗ[fibreEval x] ℂ where
  toFun t := fibreEval x (b.repr t j)
  map_add' t v := by simp only [map_add,Finsupp.add_apply]
  map_smul' a t := by simp only [map_smul,Finsupp.smul_apply,smul_eq_mul,map_mul]

/-- Separation by fibre functionals, not separation by stalk maps. -/
theorem section_zero (hD : SNC Y.π D) (hG : G.VB) {s : G.Raw} (hs : G.RegAt x s)
    (he : ∀ᶠ z in 𝓝 x, z.val.support ∉ D → ∀ e : G z →ₛₗ[fibreEval z] ℂ, e (s z) = 0) :
    s x = 0 := by
  classical
  obtain ⟨ι,hι,W,hW,h⟩ := hG x
  let := Fintype.ofFinite ι
  obtain ⟨v,hv,hb⟩ := ModSh.freeOn_iff_basis.mp h
  have hx := mem_of_mem_nhds hW
  obtain ⟨b,hb'⟩ := hb x hx
  obtain ⟨a,ha,he'⟩ := expand hs (fun j => hv j hx) b hb'
  have hz (j : ι) : a j x = 0 := by
    apply coeff_zero hD (ha j)
    filter_upwards [hW,he,he'] with z hWz hez hez' hd
    obtain ⟨c,hc⟩ := hb z hWz
    have hp := hez hd (proj (G := G) c j)
    change fibreEval z (c.repr (s z) j) = 0 at hp
    rw [← hez'] at hp
    simp_rw [← hc] at hp
    exact (congrArg (fibreEval z) (congrFun (c.repr_sum_self (fun k => a k z)) j)).symm.trans hp
  rw [← he'.self_of_nhds]
  simp [hz]

variable {f g : ∀ y, F y →ₗ[(HolSheaf Y.ratPt) y] G y}

theorem hom_ext (hD : SNC Y.π D) (hG : G.VB) (hx : x ∈ U)
    (hf : F.HomRegOn G U f) (hg : F.HomRegOn G U g)
    (he : ∀ᶠ z in 𝓝 x, z.val.support ∉ D → ∀ (t : F z) (e : G z →ₛₗ[fibreEval z] ℂ),
        e (f z t) = e (g z t)) : f x = g x := by
  apply LinearMap.ext
  intro t
  obtain ⟨s,hs,es⟩ := F.exists_regAt t
  rw [← es, ← sub_eq_zero]
  apply section_zero hD hG ((hf.sub hg) hx hs)
  filter_upwards [he] with z hz hd e
  change e (f z (s z) - g z (s z)) = 0
  rw [map_sub, hz hd, sub_self]

end LocalMatrix

/-- A source frame and regular target columns on one open. Their ranks
may vary between components of the covering. -/
structure LocalMatrix (F G : ModSh.{0,0,0} 𝓐) where
  U : Set Y.ratPt
  isOpen : IsOpen U
  n : ℕ
  v : Fin n → F.Raw
  hv : ∀ j, F.RegOn U (v j)
  basis : ∀ z, z ∈ U → ∃ b : Basis (Fin n) (𝓐 z) (F z), ∀ j, b j = v j z
  col : Fin n → G.Raw
  reg : ∀ j, G.RegOn U (col j)

namespace LocalMatrix
variable (A : LocalMatrix F G)
open scoped Classical in
def map (z : Y.ratPt) : F z →ₗ[𝓐 z] G z :=
  if hz : z ∈ A.U then (A.basis z hz).choose.constr (𝓐 z) (fun j => A.col j z) else 0

theorem map_v (hx : x ∈ A.U) (j : Fin A.n) : A.map x (A.v j x) = A.col j x := by
  rw [map, dite_eq_left hx, ← (A.basis x hx).choose_spec j, Basis.constr_basis]

theorem hol : F.HomRegOn G A.U A.map := by
  intro y hy s hs
  obtain ⟨b,hb⟩ := A.basis y hy
  obtain ⟨a,ha,he⟩ := expand hs (fun j => A.hv j hy) b hb
  have h := G.regAt_sum (I := Finset.univ) (s := fun j => a j • A.col j)
    (fun j _ => (ha j).smul (A.reg j hy))
  apply h.congr
  filter_upwards [he,A.isOpen.mem_nhds hy] with z hz hz'
  simp only [Finset.sum_apply, Pi.smul_apply', ← hz,map_sum,map_smul,A.map_v hz']

variable {ι : Type} (B : ι → LocalMatrix F G)

def Compatible (D : Set Y.X) : Prop :=
  ∀ i j z, z ∈ (B i).U → z ∈ (B j).U → z.val.support ∉ D →
    ∀ (k : Fin (B i).n) (e : G z →ₛₗ[fibreEval z] ℂ),
      e ((B i).col k z) = e ((B j).map z ((B i).v k z))

theorem overlap (hD : SNC Y.π D) (hG : G.VB) (hc : Compatible B D)
    (i j : ι) (hi : x ∈ (B i).U) (hj : x ∈ (B j).U) : (B i).map x = (B j).map x := by
  refine hom_ext hD hG (U := (B i).U ∩ (B j).U) ⟨hi,hj⟩
    ((B i).hol.mono Set.inter_subset_left) ((B j).hol.mono Set.inter_subset_right) ?_
  filter_upwards [(B i).isOpen.mem_nhds hi,(B j).isOpen.mem_nhds hj] with z hz hz' hd t e
  obtain ⟨b,hb⟩ := (B i).basis z hz
  rw [← b.sum_repr t]
  simp only [map_sum,map_smul,map_smulₛₗ,hb,(B i).map_v hz,hc i j z hz hz' hd]

def arrow (hD : SNC Y.π D) (hG : G.VB) (cover : ∀ z, ∃ i, z ∈ (B i).U)
    (hc : Compatible B D) : LocalArrow F G where
  Index := ι
  U i := (B i).U
  isOpen i := (B i).isOpen
  cover := cover
  map i := (B i).map
  hol i := (B i).hol
  overlap i j _ hi hj := overlap B hD hG hc i j hi hj

theorem arrow_col (hD : SNC Y.π D) (hG : G.VB) (cover : ∀ z, ∃ i, z ∈ (B i).U)
    (hc : Compatible B D) (i : ι) (hi : x ∈ (B i).U) (k : Fin (B i).n) :
    (arrow B hD hG cover hc).glue x ((B i).v k x) = (B i).col k x := by
  rw [(arrow B hD hG cover hc).glue_eq i x hi]
  exact (B i).map_v hi k

#print axioms coeff_zero
#print axioms section_zero
#print axioms hom_ext
#print axioms hol
#print axioms overlap
#print axioms arrow_col
end LocalMatrix
end Positive.Active.Deng.AlgebraicBlocks
end
