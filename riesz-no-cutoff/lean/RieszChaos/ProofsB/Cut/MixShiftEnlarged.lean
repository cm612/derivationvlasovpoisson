module
public import RieszChaos.ProofsB.Cut.MixShiftBall
public import RieszChaos.ProofsB.Cut.MixShiftShell
public import RieszChaos.ProofsB.Cut.SwcMixField
public import RieszChaos.ProofsB.Cut.MixJetMajorantSecond
public import RieszChaos.ProofsB.Mid.MidEnlargedImpulse

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 MeasureTheory Set Finset
open scoped Interval ENNReal

set_option maxHeartbeats 650000 in
theorem cut_mix_shift_enlarged (V : CutTrial)
    (hm : CutMixture V.α V.T V.g V.flow.Φ V.F) (hαl : 3/2 < V.α) (hα2 : V.α ≤ 2) :
    ∃ C : ℝ,0≤C ∧ ∃ u₀ : ℝ,0<u₀ ∧ u₀≤1 ∧
      ∀ N : ℕ,1≤N→∀ s∈Icc 0 V.T,∀ L : ℝ,0<L→L≤u₀→∀ B c : ℝ,0<c→c≤B→4*B≤1→B≤L→∀ ζ : Pos,∀ p : Phase,
        Integrable (fun z=>‖rieszKernel V.α (ζ-position z)‖*midEnlargedImpulse V.α V.flow.Φ s L B c p z)
          (vlasovMeasure (V.F N) s) ∧
        ∫ z,‖rieszKernel V.α (ζ-position z)‖*midEnlargedImpulse V.α V.flow.Φ s L B c p z
          ∂(vlasovMeasure (V.F N) s) ≤ C*(shellJ B c : ℝ)*B^(4-2*V.α) := by
  obtain ⟨C,hC,u₀,hu₀,hu₁,hW⟩ := cut_mix_shift_shell V hm hαl hα2
  refine ⟨(4:ℝ)^V.α*C*(4:ℝ)^(4-2*V.α),by positivity,u₀,hu₀,hu₁,?_⟩
  intro N hN s hs L hL hL0 B c hc hcB hB4 hBL ζ p
  have hB : 0<B := hc.trans_le hcB
  let μ := vlasovMeasure (V.F N) s
  let K (z : Phase) := ‖rieszKernel V.α (ζ-position z)‖
  let a (j : ℕ) := 2*shellA B j
  let J := Finset.range (shellJ B c)
  have ha (j : ℕ) : 0<a j := by unfold a; positivity [shellA_pos hB j]
  have ha4 (j : ℕ) : a j≤4*B := by unfold a; linarith [shellA_le_twoB hB j]
  have ha1 (j : ℕ) : a j≤1 := (ha4 j).trans hB4
  have hI (j : ℕ) : Integrable (fun z=>K z*midBallImpulse V.α V.flow.Φ s L (a j) p z) μ :=
    cut_mix_shift_ball V hm hN hs hL (hL0.trans hu₁) (ha j) ζ p
  have hsum : (fun z=>K z*midEnlargedImpulse V.α V.flow.Φ s L B c p z)=fun z=>
      (4:ℝ)^V.α*∑ j∈J,K z*midBallImpulse V.α V.flow.Φ s L (a j) p z := by
    funext z
    unfold midEnlargedImpulse J a
    rw [←Finset.mul_sum]
    ring
  change Integrable (fun z=>K z*midEnlargedImpulse V.α V.flow.Φ s L B c p z) μ ∧ _
  rw [hsum]
  refine ⟨(integrable_finsetSum J (fun j _=>hI j)).const_mul _,?_⟩
  rw [integral_const_mul,integral_finsetSum _ (fun j _=>hI j)]
  have H (j : ℕ) : (∫ z,K z*midBallImpulse V.α V.flow.Φ s L (a j) p z ∂μ)≤C*(4*B)^(4-2*V.α) :=
    (hW N hN s hs L hL hL0 (a j) (ha j) ((ha4 j).trans (by gcongr)) ζ p).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (ha j).le (ha4 j) (by linarith)) hC)
  have Hsum := Finset.sum_le_sum (fun j (_ : j∈J)=>H j)
  refine (mul_le_mul_of_nonneg_left Hsum (by positivity : 0≤(4:ℝ)^V.α)).trans_eq ?_
  simp only [sum_const,nsmul_eq_mul,J,card_range]
  rw [Real.mul_rpow (by norm_num : 0≤(4:ℝ)) hB.le]
  ring

end RieszChaos.ProofsB
