module

public import RieszChaos.ProofsB.ZeroSub.ZsbGeneratorJet
public import RieszChaos.ProofsB.ZeroSub.ZsbWeight
public import RieszChaos.ProofsB.ZeroSub.ZsrDataFixed

/-! # One common choice of backward kernels for all admissible weights -/
@[expose] public section

open MeasureTheory Set RieszChaos.Proofs

namespace RieszChaos.ProofsB

attribute [local instance] zsb_pair_smul

variable {α T : ℝ} {f : ℝ → Phase → ℝ} {g : Phase → ℝ} {χ : ℝ → ℝ}
  {D : LinearisedData α T f} {F : ℕ → ℝ → Phase → ℝ}

def ZsbRealisation (P : ZsbArray D F χ) : Prop :=
  ∀ R hR n hn, let B := P R hR n hn;
    ContinuousOn B.TR (profileTimeInterval T) ∧
      ∃ _hp : IsProbabilityMeasure (vlasovMeasure (F n) 0), ∃ hT : 0 < T + 1, ∃ hK : SmoothKernelFamily (vlasovMeasure (F n) 0)
        (profileTimeInterval T) (regularisedPulledBackKernel α χ R (F n) D.Φ),
        B.P = kp10P (kp_global_of_smooth hT.le hK) (kpExt B.TR 0 (T + 1))

theorem zsb_array (hα : IsRieszExponent α) (hf : FlatProfile α T f)
    (hg : ZlgEnvelope f g) (D : LinearisedData α T f) (hχ : SmoothCutoff χ) :
    ∃ P : ZsbArray D (zsbF hα hf g) χ, ZsbRealisation P := by
  have H := zsb_family hα hf hg
  have hT : 0 < T + 1 := by linarith [H.hT]
  have hK := fun (R : ℝ) (hR : 0 < R) (n : ℕ) (hn : 1 ≤ n) =>
    zsb_rk_smoothFamily hα (zsb_slice hα hf hg hn)
      (zsb_row_frame hα hf hg D.frame.characteristics n) hχ hR
  have hp : ∀ n, IsProbabilityMeasure (vlasovMeasure (zsbF hα hf g n) 0) :=
    fun n => zer_oneParticle_isProb _ (H.prob n 0 (FlatM4.pr_zero_mem_interval hf))
  choose P hP using fun R hR n hn => zsr_backwardData D hT.le (hK R hR n hn)
  exact ⟨P, fun R hR n hn => ⟨(hP R hR n hn).1, hp n, hT, hK R hR n hn, (hP R hR n hn).2⟩⟩

#print axioms zsb_array

end RieszChaos.ProofsB
