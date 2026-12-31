module

public import RieszChaos.ProofsB.Cut.MixJetAnnulusBall
public import RieszChaos.ProofsB.Cut.MixJetAnnulusBallFirst
public import RieszChaos.ProofsB.Mid.MidEnlargedImpulseL1
public import RieszChaos.ProofsB.Mid.MidEnlargedImpulseL2

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 MeasureTheory Set Finset
open scoped Interval ENNReal

set_option maxHeartbeats 650000 in
theorem cut_mix_enlarged_impulse_L1 (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F) :
    ∃ C : ℝ,0≤C ∧
      ∀ N : ℕ,1≤N → ∀ s∈Icc 0 D.T,∀ L : ℝ,0<L→L≤1→∀ B c : ℝ,0<c→c≤B→4*B≤1→∀ p : Phase,
        Integrable (midEnlargedImpulse D.α D.flow.Φ s L B c p) (vlasovMeasure (D.F N) s) ∧
        ∫ z,midEnlargedImpulse D.α D.flow.Φ s L B c p z ∂(vlasovMeasure (D.F N) s)
          ≤ C*L*(shellJ B c : ℝ)*B^(3-D.α) := by
  obtain ⟨C,hC,hW⟩ := cut_mix_ball_impulse_L1 D hm
  refine ⟨(4:ℝ)^D.α*C*(4:ℝ)^(3-D.α),by positivity,?_⟩
  intro N hN s hs L hL hL1 B c hc hcB hB4 p
  have hB : 0<B := hc.trans_le hcB
  let μ := vlasovMeasure (D.F N) s
  let a (j : ℕ) := 2*shellA B j
  let J := Finset.range (shellJ B c)
  have ha (j : ℕ) : 0<a j := by unfold a; positivity [shellA_pos hB j]
  have ha4 (j : ℕ) : a j≤4*B := by unfold a; linarith [shellA_le_twoB hB j]
  have ha1 (j : ℕ) : a j≤1 := (ha4 j).trans hB4
  have hI (j : ℕ) : Integrable (fun z=>midBallImpulse D.α D.flow.Φ s L (a j) p z) μ :=
    (hW N hN s hs L hL hL1 (a j) (ha j) p).1
  have hsum : (fun z=>midEnlargedImpulse D.α D.flow.Φ s L B c p z)=fun z=>
      (4:ℝ)^D.α*∑ j∈J,midBallImpulse D.α D.flow.Φ s L (a j) p z := by
    funext z
    unfold midEnlargedImpulse J a
    rfl
  change Integrable (fun z=>midEnlargedImpulse D.α D.flow.Φ s L B c p z) μ ∧ _
  rw [hsum]
  refine ⟨(integrable_finsetSum J (fun j _=>hI j)).const_mul _,?_⟩
  rw [integral_const_mul,integral_finsetSum _ (fun j _=>hI j)]
  have H (j : ℕ) : (∫ z,midBallImpulse D.α D.flow.Φ s L (a j) p z ∂μ)≤C*L*(4*B)^(3-D.α) :=
    (hW N hN s hs L hL hL1 (a j) (ha j) p).2.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (ha j).le (ha4 j) (by linarith [D.hα.2])) (by positivity : 0≤C*L))
  have Hsum := Finset.sum_le_sum (fun j (_ : j∈J)=>H j)
  refine (mul_le_mul_of_nonneg_left Hsum (by positivity : 0≤(4:ℝ)^D.α)).trans_eq ?_
  simp only [sum_const,nsmul_eq_mul,J,card_range]
  rw [Real.mul_rpow (by norm_num : 0≤(4:ℝ)) hB.le]
  ring

set_option maxHeartbeats 650000 in
theorem cut_mix_enlarged_impulse_L2 (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F) (hα2 : D.α ≤ 2) :
    ∃ C : ℝ,0≤C ∧ ∃ u₀ : ℝ,0<u₀ ∧ u₀≤1 ∧
      ∀ N : ℕ,1≤N → ∀ s∈Icc 0 D.T,∀ L : ℝ,0<L→L≤u₀→∀ B c : ℝ,0<c→c≤B→4*B≤1→∀ p : Phase,
        Integrable (fun z=>midEnlargedImpulse D.α D.flow.Φ s L B c p z^2) (vlasovMeasure (D.F N) s) ∧
        ∫ z,midEnlargedImpulse D.α D.flow.Φ s L B c p z^2 ∂(vlasovMeasure (D.F N) s)
           ≤ C*L*(shellJ B c : ℝ)^2*B^(4-2*D.α) := by
  obtain ⟨C,hC,u₀,hu₀,hu₁,H⟩ := cut_mix_ball_impulse_L2 D hm hα2
  refine ⟨((4:ℝ)^D.α)^2*C*(4:ℝ)^(4-2*D.α),by positivity,u₀,hu₀,hu₁,?_⟩
  intro N hN s hs L hL hL0 B c hc hcB hB4 p
  let μ := vlasovMeasure (D.F N) s
  let a (j : ℕ) := 2*shellA B j
  let J := Finset.range (shellJ B c)
  let F (j : ℕ) (z : Phase) := midBallImpulse D.α D.flow.Φ s L (a j) p z
  have hB : 0<B := hc.trans_le hcB
  have ha (j : ℕ) : 0<a j := by unfold a; positivity [shellA_pos hB j]
  have ha4 (j : ℕ) : a j≤4*B := by unfold a; linarith [shellA_le_twoB hB j]
  have ha1 (j : ℕ) : a j≤1 := (ha4 j).trans hB4
  have hrow (j : ℕ) := H N hN s hs L hL hL0 (a j) (ha j) (ha1 j) p
  have hF0 (j : ℕ) (z : Phase) : 0≤F j z := by
    unfold F midBallImpulse
    rw [intervalIntegral.integral_of_le hL.le]
    exact integral_nonneg (fun u=>indicator_nonneg (fun _ _=>Real.rpow_nonneg (ha j).le _) _)
  have hFm (j : ℕ) : AEStronglyMeasurable (F j) μ := by
    refine ((hrow j).1.aestronglyMeasurable.aemeasurable.sqrt.aestronglyMeasurable).congr (ae_of_all _ fun z=>?_ )
    exact Real.sqrt_sq (hF0 j z)
  let S (z : Phase) := ∑ j∈J,F j z
  have hSm : AEStronglyMeasurable S μ := by
    have Hm := Finset.aestronglyMeasurable_sum J (fun j _=>hFm j)
    convert Hm using 1
    funext z
    simp [S,Finset.sum_apply]
  have hcomp (z : Phase) : S z^2≤(J.card:ℝ)*∑ j∈J,F j z^2 := by
    exact sq_sum_le_card_mul_sum_sq (s:=J) (f:=fun j=>F j z)
  have hI : Integrable (fun z=>(J.card:ℝ)*∑ j∈J,F j z^2) μ :=
    (integrable_finsetSum J (fun j _=>(hrow j).1)).const_mul _
  have hSI : Integrable (fun z=>S z^2) μ :=
    hI.mono' (hSm.pow 2) (ae_of_all _ fun z=>by rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]; exact hcomp z)
  have he (z : Phase) : midEnlargedImpulse D.α D.flow.Φ s L B c p z=(4:ℝ)^D.α*S z := rfl
  simp_rw [he,mul_pow]
  refine ⟨hSI.const_mul _,?_⟩
  rw [integral_const_mul]
  have HH := integral_mono hSI hI hcomp
  rw [integral_const_mul,integral_finsetSum _ (fun j _=>(hrow j).1)] at HH
  refine (mul_le_mul_of_nonneg_left HH (sq_nonneg _)).trans ?_
  have Hs := Finset.sum_le_sum (fun j (_ : j∈J)=>
    (hrow j).2.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (ha j).le (ha4 j) (by linarith)) (by positivity : 0≤C*L)))
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left Hs (by positivity)) (sq_nonneg _)).trans_eq ?_
  simp only [sum_const,nsmul_eq_mul,J,card_range]
  rw [Real.mul_rpow (by norm_num : 0≤(4:ℝ)) hB.le]
  ring

end RieszChaos.ProofsB
