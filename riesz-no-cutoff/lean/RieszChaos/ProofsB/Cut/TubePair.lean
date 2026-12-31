module

public import RieszChaos.ProofsB.Cut.TubePeel

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Function
open scoped ENNReal

theorem cut_tube_pair {ι X : Type} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace X] (ν : Measure X) [SigmaFinite ν]
    (i j : ι) (hij : i ≠ j) (R : Finset ι) (hi : i ∉ R) (hj : j ∉ R)
    (Q : (ι → X) → ℝ≥0∞) (hQ : Measurable Q)
    (hfix : ∀ x u v, Q (update (update x i u) j v) = Q x)
    (B : X × X → ℝ≥0∞) (hB : Measurable B)
    {K : ℝ≥0∞} (hmass : (∫⁻ p, B p ∂ν.prod ν) ≤ K) (z : ι → X) :
    lmarginal (fun _ => ν) ({i,j} ∪ R) (fun x => B (x i,x j) * Q x) z ≤
      K * lmarginal (fun _ => ν) R Q z := by
  let μ := fun _ : ι => ν
  let F := fun x : ι → X => B (x i,x j) * Q x
  have hF : Measurable F :=
    (hB.comp ((measurable_pi_apply i).prodMk (measurable_pi_apply j))).mul hQ
  have hd : Disjoint ({i,j} : Finset ι) R := by simp [hi,hj]
  have hstep (x : ι → X) : lmarginal μ {i,j} F x ≤ K * Q x := by
    rw [lmarginal_insert _ hF (by simpa using hij : i ∉ ({j} : Finset ι)),
        lmarginal_singleton]
    have he (u v : X) : F (update (update x i u) j v) = B (u,v) * Q x := by
      simp only [F,hfix,update_self,update_of_ne hij]
    simp_rw [he]
    have hbm : Measurable (fun p : X × X => B p * Q x) := hB.mul measurable_const
    have hh := lintegral_prod (μ := ν) (ν := ν) _ hbm.aemeasurable
    rw [lintegral_mul_const _ hB] at hh
    exact hh.symm.le.trans (mul_le_mul' hmass le_rfl)
  change lmarginal μ ({i,j} ∪ R) F z ≤ _
  rw [lmarginal_union' μ _ hF hd]
  refine (lmarginal_mono hstep z).trans ?_
  unfold lmarginal
  exact (lintegral_const_mul _ (hQ.comp (measurable_updateFinset (x := z)))).le

end RieszChaos.ProofsB
