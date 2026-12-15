import JacRatios

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.EffectiveVojta

namespace Bridge434.Jac

variable {K : Type} [Field K] {X : Scheme.{0}} {π : X ⟶ Sp K}

theorem rep_of_stalk_ratios (e : ProjectiveEmbedding π) (i : Fin e.n)
    {F : Type} [Field F] (y : X.pt F) (hy : y.support ∈ (e.patch i).U)
    (s : Fin e.n → X.Raw) (hi : IsUnit (s i y.support))
    (hr : ∀ j, s j y.support = s i y.support * e.ratio i j y.support) :
    e.Rep y (fun j => y.eval (s j)) := by
  have hu := hi.map y.evalOs
  have he : hu.unit • (e.patch i).ev y = (fun j => y.eval (s j)) := by
    funext j
    change y.evalOs (s i y.support) * y.evalOs (e.ratio i j y.support) =
      y.evalOs (s j y.support)
    rw [← map_mul, ← hr j]
  rw [← he]
  exact (ProjectiveEmbedding.rep_patch hy).unit_smul hu.unit

theorem pullCoords_rep (e : ProjectiveEmbedding π) (i : Fin e.n)
    {F : Type} [Field F] [Algebra K F] (y : X.pt F)
    (_hbase : π.pt y = Sp.pt (algebraMap K F)) (hy : y.support ∈ (e.patch i).U) :
    e.Rep y (fun j => y.eval (pullCoords e j)) :=
  rep_of_stalk_ratios e i y hy (pullCoords e)
    ((pullCoords_mem_chart e i y.support).mp hy)
    (fun j => pullCoords_ratio e i j y.support hy)

end Bridge434.Jac
