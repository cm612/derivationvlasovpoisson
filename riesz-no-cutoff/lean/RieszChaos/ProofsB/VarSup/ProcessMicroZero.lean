module

public import RieszChaos.ProofsB.VarSup.ProcessPairEnvelope

/-! # The zero correction in the finite-variance range (TeX 319, 395–405) -/

@[expose] public section
namespace RieszChaos.ProofsB

open MeasureTheory Filter Set
open scoped ENNReal Topology

variable {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}

theorem varSup_micro_zero_estimate {N : ℕ} (S : ℝ → Config N → Config N)
    {s R B : ℝ} [IsProbabilityMeasure (vlasovMeasure f s)] (hB : 0 ≤ B)
    (hk : let μ := vlasovMeasure f s
          let K := fun x y => bKernel (linearisedKernel α f) s x y -
            bKernel (regularisedLinearisedKernel α χ R f) s x y
          Measurable (Function.uncurry K) ∧ IsSeparatelyCentred μ K ∧
            MemLp (Function.uncurry K) 2 (μ.prod μ) ∧ (∫ p, (K p.1 p.2)^2 ∂μ.prod μ) ≤ B^2) :
    MicroIntegrable T f S (fun _ _ => 0)
      (fun r x y => bKernel (linearisedKernel α f) r x y -
        bKernel (regularisedLinearisedKernel α χ R f) r x y) s ∧
      ENNReal.ofReal (microSubcriticalError α T f χ S (fun _ _ => 0) R s) ≤
        ENNReal.ofReal B := by
  let K := fun x y => bKernel (linearisedKernel α f) s x y -
    bKernel (regularisedLinearisedKernel α χ R f) s x y
  let _ : IsProbabilityMeasure (productMeasure (vlasovMeasure f s) N) := by
    unfold productMeasure
    infer_instance
  obtain ⟨hm,hc,h2,hb⟩ := hk
  have hmeas := measurable_pairKernelAverage (N := N) (P := K) hm
  have hi : Integrable (pairKernelAverage (N := N) K) (productLaw f s N) :=
    ((memLp_two_iff_integrable_sq hmeas.aestronglyMeasurable).mpr
      (varSup_process_pair_l2 hm h2 hc N).1).integrable (by norm_num)
  have hz (z : Config N) : particleTransportDerivative T S (fun _ _ => 0) s z = 0 := by
    simp [particleTransportDerivative]
  have hs : configSupNorm (fun _ : Config N => 0) = 0 := by simp [configSupNorm]
  constructor
  · refine ⟨integrable_zero _ _ _,?_⟩
    simp_rw [hz,zero_add]
    exact hi
  · rw [microSubcriticalError, hs, zero_add, configL1Norm]
    simp_rw [hz,zero_add]
    rw [ofReal_integral_eq_lintegral_ofReal hi.abs (ae_of_all _ fun _ => abs_nonneg _)]
    exact varSup_process_pair_l1 hm h2 hc hB hb N

end RieszChaos.ProofsB
