module
public import RieszChaos.ProofsB.InfoData.VariantS4Remainder
public import RieszChaos.ProofsB.InfoGram.ShortRemainderCentring

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory RieszChaos.Proofs
open scoped InnerProduct InnerProductSpace RealInnerProductSpace

variable {T : ℝ} {μ : Measure Phase} [IsFiniteMeasure μ]

theorem w1_variant_adjoint_Kop (D : W1VariantOperatorData T μ) {t : ℝ}
    (ht : t ∈ fixedTimeInterval T) :
    (w1VariantKop D t)† = ∫ s in (0 : ℝ)..t, (D.Tfam s)† := by
  have hsub : Set.uIcc (0 : ℝ) t ⊆ fixedTimeInterval T := by
    intro s hs
    rw [Set.uIcc_of_le ht.1] at hs
    exact ⟨hs.1, hs.2.trans ht.2⟩
  have hcontAdj : ContinuousOn (fun s : ℝ => (D.Tfam s)†) (Set.uIcc (0 : ℝ) t) := by
    have hc : Continuous (fun A : Lp ℝ 2 μ →L[ℝ]
        Lp ℝ 2 μ => A†) :=
      (ContinuousLinearMap.adjoint (𝕜 := ℝ)).continuous
    exact hc.comp_continuousOn (D.T_continuous.mono hsub)
  have hIntTadj : IntervalIntegrable (fun s : ℝ => (D.Tfam s)†) volume (0 : ℝ) t :=
    hcontAdj.intervalIntegrable
  refine ContinuousLinearMap.ext fun x => ?_
  apply ext_inner_right ℝ
  intro y
  have hIntTy : IntervalIntegrable (fun s : ℝ => D.Tfam s y) volume (0 : ℝ) t := by
    have hc : ContinuousOn (fun s : ℝ => D.Tfam s y) (Set.uIcc (0 : ℝ) t) :=
      (D.T_continuous.mono hsub).clm_apply continuousOn_const
    exact hc.intervalIntegrable
  have hIntTadjx : IntervalIntegrable (fun s : ℝ => ((D.Tfam s)†) x) volume (0 : ℝ) t := by
    have hc : ContinuousOn (fun s : ℝ => ((D.Tfam s)†) x) (Set.uIcc (0 : ℝ) t) :=
      hcontAdj.clm_apply continuousOn_const
    exact hc.intervalIntegrable
  have hL : ⟪((w1VariantKop D t)†) x, y⟫_ℝ = ∫ s in (0 : ℝ)..t, ⟪x, D.Tfam s y⟫_ℝ := by
    rw [ContinuousLinearMap.adjoint_inner_left (w1VariantKop D t) y x, w1_variant_Kop_apply D ht y]
    have hcomm := ContinuousLinearMap.intervalIntegral_comp_comm (innerSL ℝ x) hIntTy
    simpa [innerSL_apply_apply] using hcomm.symm
  have hR : ⟪(∫ s in (0 : ℝ)..t, (D.Tfam s)†) x, y⟫_ℝ =
      ∫ s in (0 : ℝ)..t, ⟪x, D.Tfam s y⟫_ℝ := by
    rw [ContinuousLinearMap.intervalIntegral_apply hIntTadj x]
    have hcomm := ContinuousLinearMap.intervalIntegral_comp_comm (innerSL ℝ y) hIntTadjx
    have hcongr : ∀ s ∈ Set.uIcc (0 : ℝ) t,
        innerSL ℝ y (((D.Tfam s)†) x) = ⟪x, D.Tfam s y⟫_ℝ := by
      intro s _
      rw [innerSL_apply_apply, real_inner_comm (((D.Tfam s)†) x) y,
        ContinuousLinearMap.adjoint_inner_left]
    have h2 : (∫ s in (0 : ℝ)..t, ⟪x, D.Tfam s y⟫_ℝ) =
        ((innerSL ℝ) y) (∫ s in (0 : ℝ)..t, ((D.Tfam s)†) x) := by
      rw [← intervalIntegral.integral_congr hcongr]
      exact hcomm
    rw [innerSL_apply_apply, real_inner_comm (∫ s in (0 : ℝ)..t, ((D.Tfam s)†) x) y] at h2
    exact h2.symm
  rw [hL, hR]

/-- `J_t = ∫_0^t (T_s + T_s^*) ds = K_t + K_t^*`. -/
theorem w1_variant_J_eq_Kop (D : W1VariantOperatorData T μ) {t : ℝ}
    (ht : t ∈ fixedTimeInterval T) :
    J_t D.Tfam t = w1VariantKop D t + (w1VariantKop D t)† := by
  have hsub : Set.uIcc (0 : ℝ) t ⊆ fixedTimeInterval T := by
    intro s hs
    rw [Set.uIcc_of_le ht.1] at hs
    exact ⟨hs.1, hs.2.trans ht.2⟩
  have hIntT : IntervalIntegrable D.Tfam volume (0 : ℝ) t :=
    (D.T_continuous.mono hsub).intervalIntegrable
  have hcontAdj : ContinuousOn (fun s : ℝ => (D.Tfam s)†) (Set.uIcc (0 : ℝ) t) := by
    have hc : Continuous (fun A : Lp ℝ 2 μ →L[ℝ]
        Lp ℝ 2 μ => A†) :=
      (ContinuousLinearMap.adjoint (𝕜 := ℝ)).continuous
    exact hc.comp_continuousOn (D.T_continuous.mono hsub)
  have hIntTadj : IntervalIntegrable (fun s : ℝ => (D.Tfam s)†) volume (0 : ℝ) t :=
    hcontAdj.intervalIntegrable
  rw [J_t]
  change (∫ s in (0 : ℝ)..t, (D.Tfam s + (D.Tfam s)†)) = w1VariantKop D t + (w1VariantKop D t)†
  rw [intervalIntegral.integral_add hIntT hIntTadj]
  change (∫ s in (0 : ℝ)..t, D.Tfam s) + (∫ s in (0 : ℝ)..t, (D.Tfam s)†) =
    w1VariantKop D t + (w1VariantKop D t)†
  rw [w1_variant_adjoint_Kop D ht]
  rfl

set_option maxHeartbeats 8000000 in
-- Both the integrated generator and the covariance remainder kill constants.
theorem w1_variant_operator_centring (D : W1VariantOperatorData T μ) {t : ℝ}
    (ht : t∈fixedTimeInterval T)
    (hcent : ∀ s∈fixedTimeInterval T,IsSeparatelyCentredKernel μ (D.K s))
    (hS : ∀ s∈fixedTimeInterval T,IsSchurKernel μ (D.K s)) :
    KillsConstants (J_t D.Tfam t) ∧ KillsConstants ((J_t D.Tfam t)†) ∧
    KillsConstants (w1VariantAdjointRemainder D t) ∧ KillsConstants ((w1VariantAdjointRemainder D t)†) := by
  have hTA (s : ℝ) (hs : s∈fixedTimeInterval T) : KillsConstants (D.Tfam s) :=
    (D.propagator.represents s hs).killsConstants (hcent s hs)
  have hTA' (s : ℝ) (hs : s∈fixedTimeInterval T) : KillsConstants ((D.Tfam s)†) :=
    (representsIntegralOperator_adjoint_proof (hS s hs)
      (D.propagator.represents s hs)).killsConstants (hcent s hs).transposed
  have hfix : FixesConstants (D.Ufam t 0) :=
    fixesConstants_of_killsConstants D.propagator D.T_continuous hTA ht
  have hint : ∀ r∈fixedTimeInterval T,∀ g : Lp ℝ 2 μ,integralCLM₂ μ (D.Tfam r g)=0 :=
    fun r hr g=>integralCLM₂_eq_zero_of_represents_of_schur (hS r hr) (hcent r hr) (D.propagator.represents r hr) g
  have havg : PreservesAverage (D.Ufam t 0) := preservesAverage_of_killsAverage D.propagator hint ht
  have hfix' := fixesConstants_adjoint_of_preservesAverage havg
  have hsub : uIcc (0:ℝ) t ⊆ fixedTimeInterval T := by
    rw [uIcc_of_le ht.1]
    exact fun s hs=>⟨hs.1,hs.2.trans ht.2⟩
  have hJ : KillsConstants (J_t D.Tfam t) := by
    intro c
    rw [w1_variant_J_eq_Kop D ht]
    change w1VariantKop D t (Lp.const 2 μ c)+((w1VariantKop D t)†) (Lp.const 2 μ c)=0
    have hTA0 : w1VariantKop D t (Lp.const 2 μ c)=0 := by
      rw [w1_variant_Kop_apply D ht]
      exact (intervalIntegral.integral_congr (fun s hs=>hTA s (hsub hs) c)).trans (by simp)
    have hcont : ContinuousOn (fun s : ℝ => (D.Tfam s)†) (uIcc 0 t) :=
      (ContinuousLinearMap.adjoint (𝕜:=ℝ)).continuous.comp_continuousOn (D.T_continuous.mono hsub)
    have hTA1 : ((w1VariantKop D t)†) (Lp.const 2 μ c)=0 := by
      rw [w1_variant_adjoint_Kop D ht,
        ContinuousLinearMap.intervalIntegral_apply hcont.intervalIntegrable]
      exact (intervalIntegral.integral_congr (fun s hs=>hTA' s (hsub hs) c)).trans (by simp)
    rw [hTA0,hTA1,add_zero]
  have hJs : (J_t D.Tfam t)†=J_t D.Tfam t := by
    rw [w1_variant_J_eq_Kop D ht]
    rw [map_add,ContinuousLinearMap.adjoint_adjoint,add_comm]
  have hR : KillsConstants (w1VariantAdjointRemainder D t) := by
    intro c
    unfold w1VariantAdjointRemainder
    rw [← w1_variant_J_eq_Kop D ht]
    change ((D.Ufam t 0)†) (D.Ufam t 0 (Lp.const 2 μ c))-Lp.const 2 μ c+ J_t D.Tfam t (Lp.const 2 μ c)=0
    rw [hfix c,hfix' c,hJ c,sub_self,add_zero]
  have hRs : (w1VariantAdjointRemainder D t)†=w1VariantAdjointRemainder D t := by
    unfold w1VariantAdjointRemainder
    simp only [map_add,map_sub,ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_adjoint,ContinuousLinearMap.adjoint_one]
    rw [add_comm ((w1VariantKop D t)†) (w1VariantKop D t)]
  exact ⟨hJ,by rw [hJs]; exact hJ,hR,by rw [hRs]; exact hR⟩

end RieszChaos.ProofsB
