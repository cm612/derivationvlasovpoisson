module
public import RieszChaos.ProofsB.SignCore.SgePathTimeCompose

@[expose] public section
open Set
open scoped ContDiff

namespace RieszChaos.ProofsB

/-- Pairing two path families preserves the larger positive-order cap. -/
theorem SgePathTimeReg.prod {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {P : E → ℝ → F} {Q : E → ℝ → G} {m : ℕ} {u R : ℝ}
    (hP : SgePathTimeReg P m u R) (hQ : SgePathTimeReg Q m u R) :
    SgePathTimeReg (fun y r => (P y r, Q y r)) m u R := by
  refine ⟨fun r hr => (hP.smooth r hr).prodMk (hQ.smooth r hr), ?_, ?_⟩
  · intro j hj x
    have hprod := (ContinuousMultilinearMap.prodL ℝ (fun _ : Fin j => E) F G).continuous
    have ht := hprod.comp_continuousOn ((hP.time j hj x).prodMk (hQ.time j hj x))
    refine ht.congr ?_
    intro r hr
    exact iteratedFDeriv_prodMk (hP.smooth r hr).contDiffAt (hQ.smooth r hr).contDiffAt
      (by exact_mod_cast hj)
  · intro j hj hjm r hr x
    rw [iteratedFDeriv_prodMk (hP.smooth r hr).contDiffAt (hQ.smooth r hr).contDiffAt
      (by exact_mod_cast hjm)]
    rw [ContinuousMultilinearMap.opNorm_prod]
    exact max_le (hP.bound j hj hjm r hr x) (hQ.bound j hj hjm r hr x)

#print axioms SgePathTimeReg.prod

end RieszChaos.ProofsB
