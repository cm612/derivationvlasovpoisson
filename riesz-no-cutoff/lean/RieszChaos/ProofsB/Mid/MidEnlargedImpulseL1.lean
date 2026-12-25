module

public import RieszChaos.ProofsB.Mid.MidBallImpulseL1
public import RieszChaos.ProofsB.Mid.MidEnlargedImpulse
public import RieszChaos.ProofsB.Mid.MidWeightedShellImpulse
public import RieszChaos.ProofsB.N2.N2Shell

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 MeasureTheory Set Finset
open scoped Interval
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

/-- The complete enlarged dyadic absolute majorant has the desired
first row L J B^(3−α) (hence L J B^(1+d) on the midpoint family). -/
theorem mid_enlarged_impulse_L1 {α T : ℝ} {f : ℝ→Phase→ℝ} {Φ : ℝ→ℝ→Phase→Phase}
    (hα2 : α≤2) (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ) :
    ∃ C : ℝ,0≤C ∧
      ∀ s∈Icc 0 T,∀ L : ℝ,0<L→L≤1→∀ B c : ℝ,0<c→c≤B→4*B≤1→∀ p : Phase,
        Integrable (midEnlargedImpulse α Φ s L B c p) (vlasovMeasure f s) ∧
        ∫ z,midEnlargedImpulse α Φ s L B c p z ∂(vlasovMeasure f s)
          ≤ C*L*(shellJ B c : ℝ)*B^(3-α) := by
  obtain ⟨C,hC,hW⟩ := mid_ball_impulse_L1 hbase hframe
  refine ⟨(4:ℝ)^α*C*(4:ℝ)^(3-α),by positivity,?_⟩
  intro s hs L hL hL1 B c hc hcB hB4 p
  have hB : 0<B := hc.trans_le hcB
  let μ := vlasovMeasure f s
  let a (j : ℕ) := 2*shellA B j
  let J := Finset.range (shellJ B c)
  have ha (j : ℕ) : 0<a j := by unfold a; positivity [shellA_pos hB j]
  have ha4 (j : ℕ) : a j≤4*B := by unfold a; linarith [shellA_le_twoB hB j]
  have ha1 (j : ℕ) : a j≤1 := (ha4 j).trans hB4
  have hI (j : ℕ) : Integrable (fun z=>midBallImpulse α Φ s L (a j) p z) μ :=
    (hW s hs L hL hL1 (a j) (ha j) p).1
  have hsum : (fun z=>midEnlargedImpulse α Φ s L B c p z)=fun z=>
      (4:ℝ)^α*∑ j∈J,midBallImpulse α Φ s L (a j) p z := by
    funext z
    unfold midEnlargedImpulse J a
    rfl
  change Integrable (fun z=>midEnlargedImpulse α Φ s L B c p z) μ ∧ _
  rw [hsum]
  refine ⟨(integrable_finsetSum J (fun j _=>hI j)).const_mul _,?_⟩
  rw [integral_const_mul,integral_finsetSum _ (fun j _=>hI j)]
  have H (j : ℕ) : (∫ z,midBallImpulse α Φ s L (a j) p z ∂μ)≤C*L*(4*B)^(3-α) :=
    (hW s hs L hL hL1 (a j) (ha j) p).2.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (ha j).le (ha4 j) (by linarith)) (by positivity : 0≤C*L))
  have Hsum := Finset.sum_le_sum (fun j (_ : j∈J)=>H j)
  refine (mul_le_mul_of_nonneg_left Hsum (by positivity : 0≤(4:ℝ)^α)).trans_eq ?_
  simp only [sum_const,nsmul_eq_mul,J,card_range]
  rw [Real.mul_rpow (by norm_num : 0≤(4:ℝ)) hB.le]
  ring

end RieszChaos.ProofsB
