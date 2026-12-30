module

public import RieszChaos.ProofsB.Mid.MidWeightedDerivativeBall
public import RieszChaos.ProofsB.Mid.MidWeightedDerivativeShell
public import RieszChaos.ProofsB.Mid.MidWeightedShellImpulse
public import RieszChaos.ProofsB.Mid.MidBallImpulse
public import RieszChaos.ProofsB.Mid.MidDerivativeShellCover

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 MeasureTheory Set Finset
open scoped Interval
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 500000

/-- Sum of physical spatial derivative residence-time weights. -/
noncomputable def midSpatialDerivativeSum (α : ℝ) (Φ : ℝ→ℝ→Phase→Phase)
    (s L B c : ℝ) (p z : Phase) : ℝ :=
  ∑ j∈Finset.range (shellJ B (c/2)),midSpatialDerivativeBallImpulse α Φ s L (shellA B j) p z

/-- Sum of physical absolute shell impulse weights at the same
closed-annulus covering scales. -/
noncomputable def midDerivativeVelocitySum (α : ℝ) (Φ : ℝ→ℝ→Phase→Phase)
    (s L B c : ℝ) (p z : Phase) : ℝ :=
  ∑ j∈Finset.range (shellJ B (c/2)),midBallImpulse α Φ s L (shellA B j) p z

/-- Both force-weighted derivative time majorants, with exact
B^(2−α) and B^(4−2α) powers. Only the chosen arbitrarily small
c^-ε factor appears at the endpoint in the spatial derivative. -/
theorem mid_weighted_derivative_sums {α T : ℝ} {f : ℝ→Phase→ℝ} {Φ : ℝ→ℝ→Phase→Phase}
    (hα : IsRieszExponent α) (hα2 : α≤2) {ε : ℝ} (hε : 0<ε) (hε1 : ε<1)
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ) :
    ∃ C : ℝ,0≤C ∧ ∃ u₀ : ℝ,0<u₀ ∧ u₀≤1 ∧
      ∀ s∈Icc 0 T,∀ L : ℝ,0<L→L≤u₀→∀ B c : ℝ,0<c→c≤B→2*B≤1→∀ ζ : Pos,∀ p : Phase,
      let G (z : Phase) := ‖rieszKernel α (ζ-position z)‖
      let S1 := midSpatialDerivativeSum α Φ s L B c p
      let S2 := midDerivativeVelocitySum α Φ s L B c p
      let μ := vlasovMeasure f s
      Integrable (fun z=>G z*S1 z) μ ∧ Integrable (fun z=>G z*S2 z) μ ∧
      (∫ z,G z*S1 z ∂μ)≤C*(shellJ B (c/2):ℝ)*c^(-ε)*B^(2-α) ∧
      (∫ z,G z*S2 z ∂μ)≤C*(shellJ B (c/2):ℝ)*B^(4-2*α) := by
  obtain ⟨C1,hC1,u1,hu1,hu11,H1⟩ := mid_force_weighted_spatial_derivative_shell hα hα2 hε hε1 hbase hframe
  obtain ⟨C2,hC2,u2,hu2,hu21,H2⟩ := mid_force_weighted_shell_impulse hα hα2 hbase hframe
  let D1 := C1*(2:ℝ)^ε*(2:ℝ)^(2-α)
  let D2 := C2*(2:ℝ)^(4-2*α)
  let C := max D1 D2
  have hC : 0≤C := (show 0≤D1 by unfold D1; positivity).trans (le_max_left _ _)
  let u₀ := min u1 u2
  have hu₀ : 0<u₀ := lt_min hu1 hu2
  have hu01 : u₀≤1 := (min_le_left _ _).trans hu11
  refine ⟨C,hC,u₀,hu₀,hu01,?_⟩
  intro s hs L hL hL0 B c hc hcB hB2 ζ p G S1 S2 μ
  have hB : 0<B := hc.trans_le hcB
  have hc2 : 0<c/2 := by positivity
  have hL1 : L≤1 := hL0.trans hu01
  let J := Finset.range (shellJ B (c/2))
  let a (j : ℕ) := shellA B j
  have ha (j : ℕ) : 0<a j := shellA_pos hB j
  have haB (j : ℕ) : a j≤2*B := shellA_le_twoB hB j
  have ha1 (j : ℕ) : a j≤1 := (haB j).trans hB2
  have hac (j : ℕ) (hj : j∈J) : c/2<a j := shellJ_min hB hc2 (Finset.mem_range.mp hj)
  have hI1 (j : ℕ) : Integrable (fun z=>G z*midSpatialDerivativeBallImpulse α Φ s L (a j) p z) μ :=
    mid_derivative_ball_weighted_integrable hα hbase hframe hs hL hL1 (ha j) ζ p
  have hI2 (j : ℕ) : Integrable (fun z=>G z*midBallImpulse α Φ s L (a j) p z) μ :=
    mid_ball_impulse_weighted_integrable hα hbase hframe hs hL hL1 (ha j) ζ p
  have he1 : (fun z=>G z*S1 z)=(fun z=>∑ j∈J,G z*midSpatialDerivativeBallImpulse α Φ s L (a j) p z) := by
    funext z; unfold S1 midSpatialDerivativeSum J a; rw [Finset.mul_sum]
  have he2 : (fun z=>G z*S2 z)=(fun z=>∑ j∈J,G z*midBallImpulse α Φ s L (a j) p z) := by
    funext z; unfold S2 midDerivativeVelocitySum J a; rw [Finset.mul_sum]
  rw [he1,he2]
  refine ⟨integrable_finsetSum J (fun j _=>hI1 j),integrable_finsetSum J (fun j _=>hI2 j),?_,?_⟩
  · rw [integral_finsetSum J (fun j _=>hI1 j)]
    have hrow (j : ℕ) (hj : j∈J) : (∫ z,G z*midSpatialDerivativeBallImpulse α Φ s L (a j) p z ∂μ)≤D1*c^(-ε)*B^(2-α) := by
      refine (H1 s hs L hL (hL0.trans (min_le_left _ _)) (a j) (ha j) (ha1 j) ζ p).trans ?_
      have he : (a j)^(2-α-ε)=(a j)^(2-α)*(a j)^(-ε) := by rw [←Real.rpow_add (ha j)]; congr 1
      rw [he]
      have hA := Real.rpow_le_rpow (ha j).le (haB j) (by linarith : 0≤2-α)
      have hC := Real.rpow_le_rpow_of_nonpos hc2 (hac j hj).le (by linarith : -ε≤0)
      refine (mul_le_mul_of_nonneg_left (mul_le_mul hA hC (Real.rpow_nonneg (ha j).le _) (Real.rpow_nonneg (by positivity) _)) hC1).trans_eq ?_
      rw [Real.mul_rpow (by norm_num : 0≤(2:ℝ)) hB.le,Real.div_rpow hc.le (by norm_num : 0≤(2:ℝ)),
        Real.rpow_neg (by norm_num : 0≤(2:ℝ)),div_inv_eq_mul]
      unfold D1
      ring
    refine (Finset.sum_le_sum hrow).trans ?_
    simp only [sum_const,nsmul_eq_mul,J,card_range]
    calc _ = D1*(shellJ B (c/2):ℝ)*c^(-ε)*B^(2-α) := by ring
      _ ≤ _ := by gcongr; exact le_max_left _ _
  · rw [integral_finsetSum J (fun j _=>hI2 j)]
    have hrow (j : ℕ) : (∫ z,G z*midBallImpulse α Φ s L (a j) p z ∂μ)≤D2*B^(4-2*α) := by
      refine (H2 s hs L hL (hL0.trans (min_le_right _ _)) (a j) (ha j) (ha1 j) ζ p).trans ?_
      refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (ha j).le (haB j) (by linarith)) hC2).trans_eq ?_
      rw [Real.mul_rpow (by norm_num : 0≤(2:ℝ)) hB.le]
      unfold D2; ring
    refine (Finset.sum_le_sum (fun j (_ : j∈J)=>hrow j)).trans ?_
    simp only [sum_const,nsmul_eq_mul,J,card_range]
    calc _ = D2*(shellJ B (c/2):ℝ)*B^(4-2*α) := by ring
      _ ≤ _ := by gcongr; exact le_max_right _ _

end RieszChaos.ProofsB
