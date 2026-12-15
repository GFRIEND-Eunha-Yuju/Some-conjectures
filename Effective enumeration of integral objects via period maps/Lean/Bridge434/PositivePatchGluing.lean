import PositivePatchImages
import PositivePatchOverlap
import PositivePatchConnected
import PositiveConnectedCover
open AlgebraicGeometry OAI.NumberTheory.EffectiveVojta
open CategoryTheory hiding IsPreconnected
namespace Positive
noncomputable section
set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 2000
set_option backward.isDefEq.respectTransparency false
variable {M : IntermediateField ℚ ℂ} [NumberField M] {X : Scheme.{0}} {π : X ⟶ Sp M}
  {α : M} {e : ProjectiveEmbedding π} {q : EqProjective}

variable [LocallyOfFiniteType π]

theorem topology_iff (hq : q.Encodes α e) :
    PatchTopology (α : ℂ) q ↔ ∀ i, IsPreconnected (complexImage (e.patch i)) := by
  obtain ⟨n,ps⟩ := q
  have he : n = e.n := hq.1
  subst n
  unfold PatchTopology
  exact forall_congr' fun i => by rw [chart_image ps hq i]

theorem overlap_iff (hq : q.Encodes α e) :
    PatchOverlap (α : ℂ) q ↔
    (∃ i, ((e.patch i).U : Set X).Nonempty) ∧
      ∀ i j, ((e.patch i).U : Set X).Nonempty → ((e.patch j).U : Set X).Nonempty →
        ((e.patch i).U ∩ (e.patch j).U : Set X).Nonempty := by
  obtain ⟨n,ps⟩ := q
  have he : n = e.n := hq.1
  subst n
  unfold PatchOverlap
  simp only [chart_image ps hq]
  refine and_congr (exists_congr fun i => image_nonempty (e.patch i)) ?_
  refine forall_congr' fun i => forall_congr' fun j => ?_
  exact imp_congr (image_nonempty (e.patch i)) (imp_congr (image_nonempty (e.patch j)) (image_intersection i j))

theorem patches_connected (hq : q.Encodes α e) (ht : PatchTopology (α : ℂ) q)
    (ho : PatchOverlap (α : ℂ) q) : ConnectedSpace X := by
  obtain ⟨⟨i,x,hx⟩,cross⟩ := (overlap_iff hq).mp ho
  have hp := (topology_iff hq).mp ht
  have cover (y : X) : ∃ j, y ∈ (e.patch j).U := by
    obtain ⟨P,hP,hy⟩ := e.patches_cover y
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hP
    exact ⟨j,hy⟩
  have pc : PreconnectedSpace X := by
    apply (preconnectedSpace_cover_iff (fun j => ((e.patch j).U : Set X))
      (fun j => (e.patch j).U.isOpen) cover
      (fun j => patch_preconnected (e.patch j) (Sp.pt (algebraMap M ℂ)) (hp j))).mpr
    rintro c ⟨a,y,ha,hy⟩ ⟨b,z,hb,hz⟩
    obtain ⟨t,h1,h2⟩ := cross a b ⟨y,hy⟩ ⟨z,hz⟩
    exact ⟨a,b,t,ha,hb,h1,h2⟩
  exact { toPreconnectedSpace := pc, toNonempty := ⟨x⟩ }

theorem overlap_of_irreducible [IrreducibleSpace X] (hq : q.Encodes α e) :
    PatchOverlap (α : ℂ) q := by
  apply (overlap_iff hq).mpr
  constructor
  · obtain ⟨x⟩ := (inferInstance : Nonempty X)
    obtain ⟨P,hP,hx⟩ := e.patches_cover x
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hP
    exact ⟨i,x,hx⟩
  intro i j hi hj
  exact nonempty_preirreducible_inter (e.patch i).U.isOpen (e.patch j).U.isOpen hi hj

#print axioms patches_connected
#print axioms overlap_of_irreducible
end
end Positive

