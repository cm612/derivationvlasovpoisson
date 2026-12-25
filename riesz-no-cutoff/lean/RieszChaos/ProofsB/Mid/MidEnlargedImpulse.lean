module

public import RieszChaos.ProofsB.Mid.MidBallImpulse
public import RieszChaos.ProofsB.Mid.MidWeightedShellImpulse
public import RieszChaos.ProofsB.N2.N2Shell

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 MeasureTheory Set Finset
open scoped Interval
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

/-- The enlarged-ball majorant for the translated dyadic annulus.
A shell of original outer radius a_j has force amplitude
(a_j/2)^(-α) = 4^α (2a_j)^(-α). -/
noncomputable def midEnlargedImpulse (α : ℝ) (Φ : ℝ→ℝ→Phase→Phase)
    (s L B c : ℝ) (p z : Phase) : ℝ :=
  (4:ℝ)^α*∑ j∈Finset.range (shellJ B c),midBallImpulse α Φ s L (2*shellA B j) p z

/-- Weighted enlarged-shell majorant: the sole shell-count factor is
J, which is bounded by N^η in the N2 scale library. No fixed power
of the smallest cutoff c enters. -/
theorem mid_enlarged_impulse_weighted {α T : ℝ} {f : ℝ→Phase→ℝ} {Φ : ℝ→ℝ→Phase→Phase}
    (hα : IsRieszExponent α) (hα2 : α≤2) (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ) :
    ∃ C : ℝ,0≤C ∧ ∃ u₀ : ℝ,0<u₀ ∧ u₀≤1 ∧
      ∀ s∈Icc 0 T,∀ L : ℝ,0<L→L≤u₀→∀ B c : ℝ,0<c→c≤B→4*B≤1→∀ ζ : Pos,∀ p : Phase,
        Integrable (fun z=>‖rieszKernel α (ζ-position z)‖*midEnlargedImpulse α Φ s L B c p z)
          (vlasovMeasure f s) ∧
        ∫ z,‖rieszKernel α (ζ-position z)‖*midEnlargedImpulse α Φ s L B c p z
          ∂(vlasovMeasure f s) ≤ C*(shellJ B c : ℝ)*B^(4-2*α) := by
  obtain ⟨C,hC,u₀,hu₀,hu₁,hW⟩ := mid_force_weighted_shell_impulse hα hα2 hbase hframe
  refine ⟨(4:ℝ)^α*C*(4:ℝ)^(4-2*α),by positivity,u₀,hu₀,hu₁,?_⟩
  intro s hs L hL hL0 B c hc hcB hB4 ζ p
  have hB : 0<B := hc.trans_le hcB
  let μ := vlasovMeasure f s
  let K (z : Phase) := ‖rieszKernel α (ζ-position z)‖
  let a (j : ℕ) := 2*shellA B j
  let J := Finset.range (shellJ B c)
  have ha (j : ℕ) : 0<a j := by unfold a; positivity [shellA_pos hB j]
  have ha4 (j : ℕ) : a j≤4*B := by unfold a; linarith [shellA_le_twoB hB j]
  have ha1 (j : ℕ) : a j≤1 := (ha4 j).trans hB4
  have hI (j : ℕ) : Integrable (fun z=>K z*midBallImpulse α Φ s L (a j) p z) μ :=
    mid_ball_impulse_weighted_integrable hα hbase hframe hs hL (hL0.trans hu₁) (ha j) ζ p
  have hsum : (fun z=>K z*midEnlargedImpulse α Φ s L B c p z)=fun z=>
      (4:ℝ)^α*∑ j∈J,K z*midBallImpulse α Φ s L (a j) p z := by
    funext z
    unfold midEnlargedImpulse J a
    rw [←Finset.mul_sum]
    ring
  change Integrable (fun z=>K z*midEnlargedImpulse α Φ s L B c p z) μ ∧ _
  rw [hsum]
  refine ⟨(integrable_finsetSum J (fun j _=>hI j)).const_mul _,?_⟩
  rw [integral_const_mul,integral_finsetSum _ (fun j _=>hI j)]
  have H (j : ℕ) : (∫ z,K z*midBallImpulse α Φ s L (a j) p z ∂μ)≤C*(4*B)^(4-2*α) :=
    (hW s hs L hL hL0 (a j) (ha j) (ha1 j) ζ p).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (ha j).le (ha4 j) (by linarith)) hC)
  have Hsum := Finset.sum_le_sum (fun j (_ : j∈J)=>H j)
  refine (mul_le_mul_of_nonneg_left Hsum (by positivity : 0≤(4:ℝ)^α)).trans_eq ?_
  simp only [sum_const,nsmul_eq_mul,J,card_range]
  rw [Real.mul_rpow (by norm_num : 0≤(4:ℝ)) hB.le]
  ring

end RieszChaos.ProofsB
