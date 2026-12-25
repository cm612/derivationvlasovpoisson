module
public import ChaosF.Section7.Proofs.MatrixSumScales

@[expose] public section
namespace ChaosF.Proofs
open S6 S7

theorem matrix_cap_bounds {N : ℕ} (hN : 2≤N) (L : Restart N) (hlevel : L.Outer∨L.InnerL) :
    1≤charge N/L.I.d^3 ∧ charge N/L.I.d^3≤(N:ℝ)^(170807/1000000:ℝ) := by
  have hI : L.I.Scales := by
    rcases hlevel with h|h
    · exact Or.inr (Or.inl ⟨h.1,h.2.1⟩)
    · exact Or.inl ⟨h.1,h.2.1⟩
  obtain ⟨_,_,hd,_,hdD⟩ := miss_step_scales L.I hN hI
  obtain ⟨_,_,_,_,_,hd₁⟩ := pth_prop_time hN L hlevel
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hq : 0≤charge N := by unfold charge; positivity
  have hd₁₀ : 0<scd1 N := Real.rpow_pos_of_pos hn _
  constructor
  · apply (le_div_iff₀ (pow_pos hd 3)).mpr
    rw [one_mul]
    refine (pow_le_pow_left₀ hd.le hdD 3).trans_eq ?_
    unfold scD charge
    rw [←Real.rpow_natCast,←Real.rpow_mul hn.le,←Real.rpow_neg_one]
    congr 1
    norm_num
  · refine (div_le_div_of_nonneg_left hq (pow_pos hd₁₀ 3) (pow_le_pow_left₀ hd₁₀.le hd₁ 3)).trans_eq ?_
    unfold charge scd1 powScale
    rw [←Real.rpow_neg_one,←Real.rpow_natCast,←Real.rpow_mul hn.le,div_eq_mul_inv,←Real.rpow_neg hn.le,←Real.rpow_add hn]
    congr 1
    norm_num [eta]

theorem matrix_coincidence_scales {N : ℕ} (hN : 2≤N) (L : Restart N)
    (hlevel : L.Outer∨L.InnerL) :
    let M := charge N/L.I.d^3
    L.I.h^2*M*(N*scTau N^3*L.sq)≤tiny L (1/50)/scTau N ∧
    L.I.h^2*M*scTau N^2≤tiny L (1/50)/scTau N ∧
    L.I.h^2*M*(N*scTau N*(charge N*scTau N+charge N*scTau N*L.I.h/scRf N))≤
      2*(tiny L (1/50)/scTau N) ∧
    L.I.h^2*M*(N*scTau N^3*L.I.h*dPlus L.I.h N)≤
      N*scTau N^3*(L.I.h^3*M*(L.I.h+a0 L.I.d N)) := by
  intro M
  obtain ⟨ht,hth,_,_,hh,hd⟩ := pth_prop_time hN L hlevel
  obtain ⟨hM₁,hM⟩ := matrix_cap_bounds hN L hlevel
  have hM₀ : 0≤M := zero_le_one.trans hM₁
  have hH : 0<L.I.h := ht.trans_le hth
  have hn₁ : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  have hn := zero_lt_one.trans_le hn₁
  have hτ : 0<scTau N := Real.rpow_pos_of_pos hn _
  have hR : 0<scRf N := Real.rpow_pos_of_pos hn _
  have hp : 0<likelihoodScale N := Real.rpow_pos_of_pos hn _
  have hq : 0≤charge N := by unfold charge; positivity
  have hH₁ : L.I.h≤1 := hh.trans (Real.rpow_le_one_of_one_le_of_nonpos hn₁ (by norm_num [eta]))
  have hsq : L.sq≤(N:ℝ)^(-1/2:ℝ) := by
    unfold Restart.sq
    calc
      _≤Real.sqrt (charge N) := Real.sqrt_le_sqrt (mul_le_of_le_one_right hq hH₁)
      _=_ := by unfold charge; rw [Real.sqrt_eq_rpow,←Real.rpow_neg_one,←Real.rpow_mul hn.le]; congr 1; ring
  let X := (N:ℝ)^(-(1/50:ℝ))*likelihoodScale N
  have hX : 0≤X := by unfold X; positivity
  have hcap : L.I.h*M≤sch1 N*(N:ℝ)^(170807/1000000:ℝ) := mul_le_mul hh hM hM₀ (Real.rpow_nonneg hn.le _)
  have H₁ : L.I.h*M*(N*scTau N^4*L.sq)≤X := by
    calc
      _≤(sch1 N*(N:ℝ)^(170807/1000000:ℝ))*(N*scTau N^4*(N:ℝ)^(-1/2:ℝ)) := by
        apply mul_le_mul hcap
        · exact mul_le_mul_of_nonneg_left hsq (by positivity)
        · unfold Restart.sq; positivity
        · unfold sch1 powScale; positivity
      _≤X := by
        unfold X sch1 scTau powScale likelihoodScale
        conv_lhs => rw [←Real.rpow_one (N:ℝ)]
        simp only [←Real.rpow_natCast,←Real.rpow_mul hn.le,←Real.rpow_add hn]
        apply Real.rpow_le_rpow_of_exponent_le hn₁
        norm_num [eta]
  have H₂ : L.I.h*M*scTau N^3≤X := by
    refine (mul_le_mul_of_nonneg_right hcap (by positivity)).trans ?_
    unfold X sch1 scTau powScale likelihoodScale
    simp only [←Real.rpow_natCast,←Real.rpow_mul hn.le,←Real.rpow_add hn]
    apply Real.rpow_le_rpow_of_exponent_le hn₁
    norm_num [eta]
  have H₃ : L.I.h*M*scTau N^3*(L.I.h/scRf N)≤X := by
    calc
      _≤sch1 N*(N:ℝ)^(170807/1000000:ℝ)*scTau N^3*(sch1 N/scRf N) := by
        gcongr <;> unfold sch1 powScale <;> positivity
      _≤X := by
        unfold X sch1 scTau scRf powScale likelihoodScale
        simp only [div_eq_mul_inv,←Real.rpow_neg hn.le]
        simp only [←Real.rpow_natCast,←Real.rpow_mul hn.le,←Real.rpow_add hn]
        apply Real.rpow_le_rpow_of_exponent_le hn₁
        norm_num [eta]
  have hcq : (N:ℝ)*charge N=1 := by unfold charge; exact mul_inv_cancel₀ hn.ne'
  have hEq : tiny L (1/50)/scTau N=(X*L.I.h)/scTau N := by unfold tiny X; ring
  refine ⟨?_,?_,?_,?_⟩
  · rw [hEq]
    apply (le_div_iff₀ hτ).mpr
    have H := mul_le_mul_of_nonneg_right H₁ hH.le
    nlinarith only [H]
  · rw [hEq]
    apply (le_div_iff₀ hτ).mpr
    have H := mul_le_mul_of_nonneg_right H₂ hH.le
    nlinarith only [H]
  · rw [hEq,show 2*(X*L.I.h/scTau N)=(2*(X*L.I.h))/scTau N by ring]
    apply (le_div_iff₀ hτ).mpr
    have H := mul_le_mul_of_nonneg_right (add_le_add H₂ H₃) hH.le
    have he : L.I.h^2*M*(N*scTau N*(charge N*scTau N+charge N*scTau N*L.I.h/scRf N))*scTau N=
      (L.I.h*M*scTau N^3+L.I.h*M*scTau N^3*(L.I.h/scRf N))*L.I.h := by
      calc
        _=(N*charge N)*((L.I.h*M*scTau N^3+L.I.h*M*scTau N^3*(L.I.h/scRf N))*L.I.h) := by ring
        _=_ := by rw [hcq,one_mul]
    rw [he]
    nlinarith only [H]
  · have hI : L.I.Scales := by
      rcases hlevel with h|h
      · exact Or.inr (Or.inl ⟨h.1,h.2.1⟩)
      · exact Or.inl ⟨h.1,h.2.1⟩
    have ha : 0≤a0 L.I.d N := by unfold a0 scD likelihoodScale charge; positivity
    have H := (square_dPlus_le_h L.I hN hI).trans (le_add_of_nonneg_right ha)
    calc
      _=(N*scTau N^3*(L.I.h^3*M))*dPlus L.I.h N := by ring
      _≤(N*scTau N^3*(L.I.h^3*M))*(L.I.h+a0 L.I.d N) := mul_le_mul_of_nonneg_left H (by positivity)
      _=_ := by ring

end ChaosF.Proofs
