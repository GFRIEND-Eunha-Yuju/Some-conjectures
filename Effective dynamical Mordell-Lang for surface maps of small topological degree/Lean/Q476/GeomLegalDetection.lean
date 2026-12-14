import Q476.GeomLegalException
import Q476.AlgoVectorTransfer

/-! Convert paths of the actual partial map into points of the legal
graph, and test geometric polynomial certificates on those paths. -/

namespace Q476.GeomLegalDetection

open Algo GeomLegalGraph GeomKernelHeight GeomLegalException
open scoped Q476.Algo.Zariski

variable {L : Type*} [Field L] [DecidableEq L] {d t : ℕ}
    {charts : List (Fin d → PolyExpr (Fin d) L)}
    {components : Fin t → DNF (Fin d) L}

theorem realize (g : ProjectiveLoci charts components) (k : ℕ)
    (p q r : NormalPoint L d) (onS : p ∈ g.surface)
    (first : partialIterate (projectiveStep charts) k p = some q)
    (second : partialIterate (projectiveStep charts) k q = some r) :
    ∃ z : legal g k, z.val = p ∧ ends g k z = ![p.val,r.val] ∧ middle g k z = q.val := by
  have both : partialIterate (projectiveStep charts) (2*k) p = some r := by
    rw [two_mul, partialIterate_add, first]
    exact second
  have valid := fun (n : ℕ) (u : NormalPoint L d) =>
    iteratedDomain_graph g.surface (atlasDomain charts) (definedValue charts)
      (projectiveStep charts) (fun x _ y => projectiveStep_graph charts x y)
      g.maps n p onS u
  obtain ⟨hk, eqk⟩ := (valid k q).mp first
  obtain ⟨hl, eql⟩ := (valid (2*k) r).mp both
  refine ⟨⟨p, ⟨onS, hk⟩, hl⟩, rfl, ?_, congrArg Subtype.val eqk⟩
  change ![p.val, ((definedValue charts)^[2*k] p).val] = _
  rw [eql]

theorem works (g : ProjectiveLoci charts components) (k b m : ℕ)
    (P : GeomArithmeticBridge.Vector L d 2)
    (cross : ∀ z : legal g k, ∀ i j,
      vector P (ends g k z) (middle g k z) i * middle g k z j ^ (m * (4*b+2+1)) =
      vector P (ends g k z) (middle g k z) j * middle g k z i ^ (m * (4*b+2+1)))
    (p q r : NormalPoint L d) (onS : p ∈ g.surface)
    (first : partialIterate (projectiveStep charts) k p = some q)
    (second : partialIterate (projectiveStep charts) k q = some r)
    (off : p ∉ bad g k P) :
    VectorCert.WorksMv P ![p.val,r.val] q.val m (4*b+2) := by
  obtain ⟨z, hz, hx, hy⟩ := realize g k p q r onS first second
  have nonzero : vector P (ends g k z) (middle g k z) ≠ 0 := by
    intro vanishes
    exact off (subset_closure ⟨z, vanishes, hz⟩)
  rw [← hx, ← hy]
  exact ⟨_, nonzero, fun _ => rfl, cross z⟩

end Q476.GeomLegalDetection
