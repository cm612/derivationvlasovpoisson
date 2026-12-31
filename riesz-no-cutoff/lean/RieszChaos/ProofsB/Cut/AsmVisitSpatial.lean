module

public import RieszChaos.ProofsB.SwiGradC

@[expose] public section
namespace RieszChaos.ProofsB

open Set
open scoped InnerProductSpace

set_option maxHeartbeats 550000 in
/-- Streaming the relative position differentiates the switch minimum
by (-2τ_*/m^2). The large spatial derivative transverse to streaming
therefore does not enter the reference switch derivative. -/
theorem cut_asm_switch_minimum_stream (row : ScalesRow) {N : ℕ}
    (hN : 1 ≤ N) (Y W : Pos) :
    HasDerivAt (fun t : ℝ => switchMinimum row N (Y+t • W) W)
      (-2*switchMinimizer row N Y W / signm row N^2) 0 := by
  let B := predictionRadius row N (signB row N) W
  let m := signm row N
  let D := ‖W‖^2+B^2/m^2
  let τ := switchMinimizer row N Y W
  let q := ‖W‖^2/D
  let E := Y+τ • W
  have hm : 0 < m := swi_m_pos row hN
  have hB : 0 < B := predictionRadius_pos row hN (swi_signB_pos row hN) W
  have hD : 0 < D := by unfold D; positivity
  have hτ (t : ℝ) : switchMinimizer row N (Y+t • W) W = τ-t*q := by
    unfold τ q switchMinimizer
    change -⟪Y+t • W,W⟫_ℝ / D = -⟪Y,W⟫_ℝ / D - t*(‖W‖^2/D)
    rw [inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq]
    ring
  have hE (t : ℝ) : Y+t • W+(τ-t*q) • W = E+t • ((1-q) • W) := by
    unfold E
    rw [smul_smul,mul_sub,mul_one,sub_smul,sub_smul]
    abel
  have horth : ⟪E,W⟫_ℝ = -τ*(B^2/m^2) := by
    unfold E
    rw [inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq]
    unfold τ switchMinimizer
    change ⟪Y,W⟫_ℝ + (-⟪Y,W⟫_ℝ/D)*‖W‖^2 = -(-⟪Y,W⟫_ℝ/D)*(B^2/m^2)
    have hq' : -(-⟪Y,W⟫_ℝ / D)*(B^2/m^2) = (-(-⟪Y,W⟫_ℝ)*(B^2/m^2))/D := by ring
    rw [hq', eq_div_iff hD.ne', add_mul, mul_right_comm (-⟪Y,W⟫_ℝ / D), div_mul_cancel₀ _ hD.ne']
    change ⟪Y,W⟫_ℝ * D + -⟪Y,W⟫_ℝ * ‖W‖^2 = -(-⟪Y,W⟫_ℝ) * (B^2/m^2)
    unfold D
    ring
  have heq : (fun t : ℝ => switchMinimum row N (Y+t • W) W) =
      fun t : ℝ => ‖E+t • ((1-q) • W)‖^2/B^2+(τ-t*q)^2/m^2 := by
    funext t
    unfold switchMinimum
    rw [hτ]
    unfold switchQuadratic
    rw [hE]
  rw [heq]
  have hEder := (swi_norm_sq_line_deriv E ((1-q) • W)).div_const (B^2)
  have ht : HasDerivAt (fun t : ℝ => τ-t*q) (-q) 0 := by
    simpa only [id_eq,one_mul] using ((hasDerivAt_id (0:ℝ)).mul_const q).const_sub τ
  have htder := (ht.pow 2).div_const (m^2)
  refine (hEder.add htder).congr_deriv ?_
  change 2*⟪E,(1-q) • W⟫_ℝ/B^2 +
    (2:ℝ)*(τ-0*q)^(2-1)*(-q)/m^2 = -2*τ/m^2
  rw [real_inner_smul_right,horth]
  simp only [zero_mul,sub_zero,show (2:ℕ)-1 = 1 by decide,pow_one]
  field_simp [hB.ne',hm.ne']
  ring

set_option maxHeartbeats 550000 in
/-- The streaming term of the reference switch derivative has size
at most a fixed constant times the support indicator after multiplication by m. -/
theorem cut_asm_switch_stream_support {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) (row : ScalesRow) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N → ∀ Y W : Pos,
      |signm row N * deriv (fun t : ℝ =>
        smoothExtend χ ((1/4:ℝ)*switchMinimum row N (Y+t • W) W)) 0| ≤
        C*(if switchMinimum row N Y W ≤ 8 then 1 else 0) := by
  obtain ⟨M,hM,hbd⟩ := swi_se_deriv_bound hχ
  refine ⟨(3/2:ℝ)*M,by positivity,?_⟩
  intro N hN Y W
  let r := (1/4:ℝ)*switchMinimum row N Y W
  let m := signm row N
  let τ := switchMinimizer row N Y W
  have hm : 0 < m := swi_m_pos row hN
  have hd := (cut_asm_switch_minimum_stream row hN Y W).const_mul (1/4:ℝ)
  have hχ' : DifferentiableAt ℝ (smoothExtend χ) r :=
    ((contDiff_smoothExtend hχ).differentiable (by norm_num)).differentiableAt
  have hχ'' : HasDerivAt (smoothExtend χ) (deriv (smoothExtend χ) r)
      ((fun t : ℝ => (1/4:ℝ)*switchMinimum row N (Y+t • W) W) 0) := by
    simpa only [zero_smul,add_zero] using hχ'.hasDerivAt
  have hc := hχ''.comp 0 hd
  change HasDerivAt (fun t : ℝ =>
    smoothExtend χ ((1/4:ℝ)*switchMinimum row N (Y+t • W) W)) _ 0 at hc
  rw [hc.deriv]
  change |m*(deriv (smoothExtend χ) r*((1/4:ℝ)*(-2*τ/m^2)))| ≤ _
  by_cases hs : switchMinimum row N Y W ≤ 8
  · rw [ite_eq_left hs,mul_one,abs_mul,abs_mul,abs_mul,abs_of_nonneg hm.le,
      abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/4),abs_div,abs_mul,abs_neg,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2),
      abs_of_nonneg (sq_nonneg m)]
    have hτ : |τ| ≤ 3*m := swi_minimizer_le_on_support row hN Y W hs
    calc
      _ ≤ m*(M*((1/4:ℝ)*(2*(3*m)/m^2))) := by gcongr; exact hbd r
      _ = _ := by field_simp [hm.ne']; ring
  · have hs' : 2 ≤ r := by dsimp [r]; linarith [lt_of_not_ge hs]
    rw [ite_eq_right hs,swi_se_deriv_of_two_le hχ hs',zero_mul,mul_zero,abs_zero,mul_zero]


end RieszChaos.ProofsB
