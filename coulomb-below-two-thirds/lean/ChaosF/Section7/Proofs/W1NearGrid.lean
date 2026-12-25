module
public import ChaosF.Section7.Proofs.MktFourC
public import ChaosF.Section7.Proofs.W1NearGeometry

@[expose] public section
namespace ChaosF.Proofs
open Set Finset ChaosF.S6 ChaosF.S7 Classical

/-- One common logarithmic class grid suffices for the past and
whole-horizon derivative edges. -/
theorem w1_near_grid {N : ℕ} (F : Pred) (L : Restart N) (back : Bool)
    (P : Prof) (Bs : ℕ→ℝ) (T pad Cf cf Λ : ℝ) (hF : F.Setup (L.I.from' back) P Bs T pad Cf cf N)
    (hL : L.Ok F Λ) (hN : 200≤N) (hCτ : Cf*scTau N≤1/4) :
    ∃ K : ℕ,(K:ℝ)≤5*Real.log N+2 ∧
      4*logScale N^2+2*dPlus L.I.h N≤F.E.ε N*2^K ∧
      2+4*logScale N^2+4*Cf*scTau N≤scRf N*2^K := by
  have hn₁ : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  have hn₀ : 0<(N:ℝ) := zero_lt_one.trans_le hn₁
  have hεlo : 1/(N:ℝ)≤F.E.ε N := by
    unfold Env.ε coreRadius
    rw [one_div,←Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hn₁ (by linarith [hF.env.beta.2])
  have hεhi : F.E.ε N≤1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hn₁ (by linarith [hF.env.beta.1])
  have hεR : F.E.ε N≤scRf N := Real.rpow_le_rpow_of_exponent_le hn₁
    (by norm_num [eta]; linarith [hF.env.beta.1])
  have hHlo : (N:ℝ)^(-(1/2:ℝ))≤L.I.h := by
    rcases hL.level with ⟨hh,_⟩|⟨hh,_⟩
    · rw [hh]; unfold sch1 powScale
      exact Real.rpow_le_rpow_of_exponent_le hn₁ (by norm_num [eta])
    · rw [hh]; unfold scH powScale
      exact Real.rpow_le_rpow_of_exponent_le hn₁ (by norm_num [eta])
  have hh : 0<L.I.h := (Real.rpow_pos_of_pos hn₀ _).trans_le hHlo
  have hdp : dPlus L.I.h N≤1 := by
    unfold dPlus
    apply Real.rpow_le_one_of_one_le_of_nonpos _ (by norm_num)
    have H := mul_le_mul_of_nonneg_left hHlo hn₀.le
    rw [←Real.rpow_one_add' hn₀.le (by norm_num)] at H
    have H' : (1:ℝ)≤(N:ℝ)^((1/2:ℝ)) := Real.one_le_rpow hn₁ (by norm_num)
    have hEq : (1:ℝ)+ -(1/2:ℝ)=1/2 := by norm_num
    rw [hEq] at H
    exact H'.trans H
  obtain ⟨hl,hlog,hlog2⟩ := tasm_logScale N (by omega)
  have hL2 : logScale N^2≤16*N := mkt_sq_le_sixteen N (by omega) (logScale N) (zero_le_one.trans hl) hlog2
  obtain ⟨K,hK,hKl⟩ := mkt_K_choice N hN (F.E.ε N) 1 (logScale N^2)
    hεlo hεhi (by norm_num) le_rfl (sq_nonneg _) hL2
  have hK' : F.E.ε N*2^K≤F.E.ε N*2^(K+1) := by
    rw [pow_succ]
    have h : 0≤F.E.ε N*2^K := mul_nonneg ((div_nonneg zero_le_one hn₀.le).trans hεlo) (pow_nonneg (by norm_num) _)
    nlinarith only [h]
  refine ⟨K+1,by push_cast; linarith,?_,?_⟩
  · exact (by linarith [hK,hK',hdp])
  · have H := mul_le_mul_of_nonneg_right hεR (pow_nonneg (by norm_num : (0:ℝ)≤2) (K+1))
    have hK'' : 2*(4*logScale N^2+2)≤F.E.ε N*2^(K+1) := by
      calc
        _ ≤ 2*(F.E.ε N*2^K) := mul_le_mul_of_nonneg_left (by simpa only [mul_one] using hK) (by norm_num)
        _ = _ := by rw [pow_succ]; ring
    linarith only [hK'',H,hCτ, sq_nonneg (logScale N)]
end ChaosF.Proofs
