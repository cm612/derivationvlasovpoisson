module

public import RieszChaos.ProofsB.VarSup.ProcessCLT
public import RieszChaos.ProofsB.VarSup.ProcessSpectral

@[expose] public section

open Filter MeasureTheory
open scoped BigOperators Topology

namespace RieszChaos.ProofsB

variable {α T : ℝ} {f : ℝ → Phase → ℝ} {hf : BaseProfile α T f}

/-- The joint finite-grid statistics converge with any fixed spectral
truncation in the likelihood coordinates. -/
theorem varSup_process_joint (P : VarSupExperiment hf) {d m : ℕ}
    (g : Fin d → processTimeInterval T)
    (a : Fin d → Fin m → Lp ℝ 2 (vlasovMeasure f 0))
    (ha : letI := P.D.finiteMeasure; ∀ i j, integralCLM₂ (vlasovMeasure f 0) (a i j) = 0)
    (k : ℕ) :
    letI := P.W.mΩ
    letI := P.W.prob
    letI : ∀ n, IsProbabilityMeasure (initialProductLaw (f 0) n) := fun n =>
      isProbabilityMeasure_initialProductLaw_of_base hf n
    TendstoInDistribution
      (fun (n : ℕ) (z : Config n) i =>
        ((fun j => varSupProcSum (a i j) z),
          varSupProcPolynomial P (g i) k (fun x => varSupProcSum x z)))
      atTop
      (fun z i => ((fun j => P.W.W (a i j) z),
        varSupProcPolynomial P (g i) k (fun x => P.W.W x z)))
      (fun n => initialProductLaw (f 0) n) P.W.μ := by
  classical
  let _ := P.D.finiteMeasure
  let _ := P.W.mΩ
  let _ := P.W.prob
  let _ : IsProbabilityMeasure (vlasovMeasure f 0) := isProbabilityMeasure_vlasovMeasure_zero hf
  let _ : ∀ n, IsProbabilityMeasure (initialProductLaw (f 0) n) := fun n =>
    isProbabilityMeasure_initialProductLaw_of_base hf n
  let I := (Fin d × Fin m) ⊕ (Σ i : Fin d, ↥(thresholdFinset (varSupProcessRes P (g i)) k))
  let e := Fintype.equivFin I
  let b : I → Lp ℝ 2 (vlasovMeasure f 0) :=
    Sum.elim (fun ij => a ij.1 ij.2)
      (fun ij => (varSupProcessRes P (g ij.1)).b ij.2)
  have hb (i : I) : integralCLM₂ (vlasovMeasure f 0) (b i) = 0 := by
    rcases i with ij | ij
    · exact ha ij.1 ij.2
    · exact varSup_process_b_centred P (g ij.1) k ij.2 ij.2.property
  have hclt := varSup_process_clt P.W.isonormal (b ∘ e.symm) (fun i => hb (e.symm i))
  let L (x : Fin (Fintype.card I) → ℝ) (i : Fin d) : (Fin m → ℝ) × ℝ :=
    ((fun j => x (e (Sum.inl (i, j)))),
      1 / 2 * (∑ j : ↥(thresholdFinset (varSupProcessRes P (g i)) k),
        (varSupProcessRes P (g i)).lam j * (x (e (Sum.inr ⟨i, j⟩)) ^ 2 - 1)) +
        RieszChaos.m (A_t P.D.Ufam (g i)))
  have hL : Continuous L := by
    apply continuous_pi
    intro i
    refine (continuous_pi (fun j => continuous_apply _)).prodMk ?_
    refine (continuous_const.mul (continuous_finsetSum _ fun j _ => ?_)).add continuous_const
    exact continuous_const.mul (((continuous_apply _).pow 2).sub continuous_const)
  have hL_apply (v : Lp ℝ 2 (vlasovMeasure f 0) → ℝ) :
      L (fun i => v (b (e.symm i))) =
        fun i => ((fun j => v (a i j)), varSupProcPolynomial P (g i) k v) := by
    funext i
    dsimp only [L]
    simp only [e.symm_apply_apply]
    apply Prod.ext
    · rfl
    · change 1 / 2 * (∑ j : ↥(thresholdFinset (varSupProcessRes P (g i)) k),
          (varSupProcessRes P (g i)).lam j * (v ((varSupProcessRes P (g i)).b j) ^ 2 - 1)) +
          RieszChaos.m (A_t P.D.Ufam (g i)) = _
      exact congrArg (fun u : ℝ => 1 / 2 * u + RieszChaos.m (A_t P.D.Ufam (g i)))
        (Finset.sum_coe_sort (thresholdFinset (varSupProcessRes P (g i)) k)
          (fun j => (varSupProcessRes P (g i)).lam j * (v ((varSupProcessRes P (g i)).b j) ^ 2 - 1)))
  have : ∀ n, IsProbabilityMeasure (productMeasure (vlasovMeasure f 0) n) :=
    fun n => isProbabilityMeasure_initialProductLaw_of_base hf n
  have hc := TendstoInDistribution.continuous_comp hL hclt
  have hleft :
      (fun (n : ℕ) (z : Config n) => L (fun i => varSupProcSum (b (e.symm i)) z)) =
        fun (n : ℕ) (z : Config n) i =>
          ((fun j => varSupProcSum (a i j) z),
            varSupProcPolynomial P (g i) k (fun x => varSupProcSum x z)) := by
    funext n z
    exact hL_apply (fun x => varSupProcSum x z)
  have hright : (fun z => L (fun i => P.W.W (b (e.symm i)) z)) =
      fun z i => ((fun j => P.W.W (a i j) z),
        varSupProcPolynomial P (g i) k (fun x => P.W.W x z)) := by
    funext z
    exact hL_apply (fun x => P.W.W x z)
  simp only [Function.comp_def] at hc
  rwa [hleft, hright] at hc

end RieszChaos.ProofsB
