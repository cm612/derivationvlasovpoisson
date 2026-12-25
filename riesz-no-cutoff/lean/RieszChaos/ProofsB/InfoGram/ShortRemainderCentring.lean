module

public import RieszChaos.Main.ProcessData
public import RieszChaos.ProofsB.SchattenReduction
public import RieszChaos.Proofs.KernelAdjoint

/-! # The actual Hilbert--Schmidt remainder kills constants on both sides -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory RieszChaos.Proofs
open scoped InnerProduct InnerProductSpace

/-- Both the integrated tangent generator and the full adjoint
remainder inherit the exact two-sided constant cancellation. -/
theorem infoGram_short_remainder_centring {α T : ℝ} {f : ℝ→Phase→ℝ}
    (D : LinearisedPropagatorData α T f) {t : ℝ} (ht : t∈profileTimeInterval T) :
    letI : IsFiniteMeasure (vlasovMeasure f 0) := D.finiteMeasure
    KillsConstants (J_t D.Tfam t) ∧ KillsConstants ((J_t D.Tfam t)†) ∧
      KillsConstants (schattenAdjointRemainder D t) ∧
        KillsConstants ((schattenAdjointRemainder D t)†) := by
  letI : IsFiniteMeasure (vlasovMeasure f 0) := D.finiteMeasure
  let LD := LinearisedData.ofPropagatorData D
  have hA : KillsConstants (A_t D.Ufam t) :=
    A_t_killsConstants t (LD.fixesConstants t ht) (LD.adjoint_fixesConstants t ht)
  have hTA (s : ℝ) (hs : s∈profileTimeInterval T) : KillsConstants (D.Tfam s) :=
    (D.propagator.represents s hs).killsConstants (D.kernel_centred s hs)
  have hTA' (s : ℝ) (hs : s∈profileTimeInterval T) : KillsConstants ((D.Tfam s)†) :=
    (representsIntegralOperator_adjoint_proof (D.kernel_schur s hs)
      (D.propagator.represents s hs)).killsConstants (D.kernel_centred s hs).transposed
  have hsub : uIcc (0:ℝ) t ⊆ profileTimeInterval T := by
    rw [uIcc_of_le ht.1]
    exact fun s hs=>⟨hs.1,hs.2.trans ht.2⟩
  have hJ : KillsConstants (J_t D.Tfam t) := by
    intro c
    rw [J_t_eq_Kop D ht]
    change Kop D t (Lp.const 2 (vlasovMeasure f 0) c)+
      ((Kop D t)†) (Lp.const 2 (vlasovMeasure f 0) c)=0
    have hTA0 : Kop D t (Lp.const 2 (vlasovMeasure f 0) c)=0 := by
      rw [Kop_apply D ht]
      exact (intervalIntegral.integral_congr (fun s hs=>hTA s (hsub hs) c)).trans
        (by simp)
    have hcont : ContinuousOn (fun s : ℝ => (D.Tfam s)†) (uIcc 0 t) :=
      (ContinuousLinearMap.adjoint (𝕜:=ℝ)).continuous.comp_continuousOn (D.T_continuous.mono hsub)
    have hTA1 : ((Kop D t)†) (Lp.const 2 (vlasovMeasure f 0) c)=0 := by
      rw [adjoint_Kop D ht,ContinuousLinearMap.intervalIntegral_apply hcont.intervalIntegrable]
      exact (intervalIntegral.integral_congr (fun s hs=>hTA' s (hsub hs) c)).trans
        (by simp)
    rw [hTA0,hTA1,add_zero]
  have hJs : (J_t D.Tfam t)†=J_t D.Tfam t := by
    rw [J_t_eq_Kop D ht]
    simp [add_comm]
  have hAs : (A_t D.Ufam t)†=A_t D.Ufam t := by
    simp [A_t,U_t]
  have hR : KillsConstants (schattenAdjointRemainder D t) := by
    intro c
    change A_t D.Ufam t (Lp.const 2 (vlasovMeasure f 0) c)+
      J_t D.Tfam t (Lp.const 2 (vlasovMeasure f 0) c)=0
    rw [hA c,hJ c,add_zero]
  have hRs : (schattenAdjointRemainder D t)†=schattenAdjointRemainder D t := by
    simp [schattenAdjointRemainder,hAs,hJs]
  exact ⟨hJ,by rw [hJs]; exact hJ,hR,by rw [hRs]; exact hR⟩

end RieszChaos.ProofsB
