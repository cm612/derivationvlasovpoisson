module
public import ChaosF.Section5.Proofs.CentralTrapActual
public import ChaosF.Section5.Proofs.CentralEndPrice

@[expose] public section
namespace ChaosF.Proofs
open S5 Finset Classical

theorem central_trap_val {χ : ℝ→ℝ} (hχ : RadialCutoff χ) {C : ℝ}
    (hC : CentralClipData (theta χ 1) (fun x => (clipPhi χ 1 x).1) C)
    (F : Phase×Phase→ℝ) (hF : ContDiff ℝ 3 F) {ell W : ℝ} (hell : 0<ell) (hW : 0≤W)
    (h3 : ∀ x,‖x‖≤2*ell→‖iteratedFDeriv ℝ 3 F x‖≤W/ell^3) (x y : Phase) :
    |trap χ ell F x y|≤4*W*(centralCapNorm (ell⁻¹ • x,ell⁻¹ • y))^3 := by
  obtain ⟨hG,hG3⟩ := central_trap_scale F hF hell hW h3
  rw [central_trap_normal_eq χ F hF hell x y]
  rw [←central_norm_trap_eq χ (fun z : Phase×Phase=>F (ell • z)) (ell⁻¹ • x,ell⁻¹ • y)]
  exact central_norm_trap_cubic hχ hC _ hG hW hG3 _

theorem central_trap_end {N : ℕ} {χ : ℝ→ℝ} (hχ : RadialCutoff χ) {C : ℝ}
    (hC : CentralClipData (theta χ 1) (fun x => (clipPhi χ 1 x).1) C)
    (F : Phase×Phase→ℝ) (hF : ContDiff ℝ 3 F) (a : Fin N→Fin N→Phase)
    (e : Fin N→Phase) (R : Fin N→ℝ) (A : Finset (Fin N)) {ell tc W Λ : ℝ} (hell : 0<ell)
    (hW : 0≤W) (hΛ : 1≤Λ)
    (h3 : ∀ x,‖x‖≤2*ell→‖iteratedFDeriv ℝ 3 F x‖≤W/ell^3)
    (i j : Fin N) (hJi : ((edges a tc i).card:ℝ)≤Λ) (hJj : ((edges a tc j).card:ℝ)≤Λ)
    (hei : ‖e i-∑ k∈univ.erase i,a i k‖≤R i) (hej : ‖e j-∑ k∈univ.erase j,a j k‖≤R j) :
    |trap χ ell F (e i) (e j)-(∑ k∈edges a tc i,trap χ ell F (a i k) 0)-
      (∑ k∈edges a tc j,trap χ ell F 0 (a j k))|≤
      1300*C*Λ^4*W*centralEndPrice χ a ell tc R A i j := by
  have hC0 : 0≤C := zero_le_one.trans hC.Cpos
  have hΛ0 : 0≤Λ := zero_le_one.trans hΛ
  have hΛ4 : 1≤Λ^4 := one_le_pow₀ hΛ
  have hCΛ : 1≤C*Λ^4 := one_le_mul_of_one_le_of_one_le hC.Cpos hΛ4
  have hval := central_trap_val hχ hC F hF hell hW h3
  unfold centralEndPrice
  by_cases hex : i∈A ∨ j∈A
  · rw [if_pos hex]
    have hc (x y : Phase) : |trap χ ell F x y|≤4*W :=
      (hval x y).trans (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (central_cap_nonneg _) (central_cap_le_one _)))
    have hci (k : Fin N) : |trap χ ell F (a i k) 0|≤4*W*centralCapNorm (ell⁻¹ • a i k) := by
      apply (hval (a i k) 0).trans
      rw [smul_zero,central_cap_pair,show centralCapNorm (0:Phase)=0 by simp [centralCapNorm],max_eq_left (central_cap_nonneg _)]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [pow_succ]
      exact mul_le_of_le_one_left (central_cap_nonneg _) (pow_le_one₀ (central_cap_nonneg _) (central_cap_le_one _))
    have hcj (k : Fin N) : |trap χ ell F 0 (a j k)|≤4*W*centralCapNorm (ell⁻¹ • a j k) := by
      apply (hval 0 (a j k)).trans
      rw [smul_zero,central_cap_pair,show centralCapNorm (0:Phase)=0 by simp [centralCapNorm],max_eq_right (central_cap_nonneg _)]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [pow_succ]
      exact mul_le_of_le_one_left (central_cap_nonneg _) (pow_le_one₀ (central_cap_nonneg _) (central_cap_le_one _))
    have hs₁ : |∑ k∈edges a tc i,trap χ ell F (a i k) 0|≤4*W*rowZ a ell tc i := by
      rw [←(central_row_cap_sum a hell i (tc:=tc)).2.1,mul_sum]
      exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _=>hci k)
    have hs₂ : |∑ k∈edges a tc j,trap χ ell F 0 (a j k)|≤4*W*rowZ a ell tc j := by
      rw [←(central_row_cap_sum a hell j (tc:=tc)).2.1,mul_sum]
      exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _=>hcj k)
    let B := centralExceptionalPrice χ a ell tc i j
    have hZi := (central_row_nonneg a hell i (tc:=tc)).2.1
    have hZj := (central_row_nonneg a hell j (tc:=tc)).2.1
    have hB : 0≤B := by unfold B centralExceptionalPrice; positivity
    have hsmall : |trap χ ell F (e i) (e j)-(∑ k∈edges a tc i,trap χ ell F (a i k) 0)-
        (∑ k∈edges a tc j,trap χ ell F 0 (a j k))|≤4*W*B := by
      unfold B centralExceptionalPrice
      nlinarith only [abs_sub (trap χ ell F (e i) (e j)-(∑ k∈edges a tc i,trap χ ell F (a i k) 0)) (∑ k∈edges a tc j,trap χ ell F 0 (a j k)),
        abs_sub (trap χ ell F (e i) (e j)) (∑ k∈edges a tc i,trap χ ell F (a i k) 0),hc (e i) (e j),hs₁,hs₂,
        show 0≤W*((‖coefC (clipPhi χ ell) a i‖+‖coefC (clipPhi χ ell) a j‖)/ell) by positivity]
    exact hsmall.trans (by
      have hh := mul_le_mul_of_nonneg_right (show 4≤1300*C*Λ^4 by nlinarith only [hCΛ]) (mul_nonneg hW hB)
      nlinarith only [hh])
  · rw [if_neg hex]
    have h := central_trap_actual hχ hC F hF a e R hell hW hΛ h3 i j hJi hJj hei hej
    let B := centralGoodPrice a ell tc R i j+centralGoodPrice a ell tc R j i
    have hB : 0≤B := add_nonneg (central_good_price_nonneg a hell R i j ((norm_nonneg _).trans hei))
      (central_good_price_nonneg a hell R j i ((norm_nonneg _).trans hej))
    have hp : (2*Λ+1)^3≤27*Λ^3 := by
      have hh := pow_le_pow_left₀ (show 0≤2*Λ+1 by positivity) (show 2*Λ+1≤3*Λ by linarith) 3
      nlinarith only [hh]
    have hp' : Λ^3≤Λ^4 := by
      have hh := mul_le_mul_of_nonneg_right hΛ (show 0≤Λ^3 by positivity)
      nlinarith only [hh]
    have hcoef : 2*(16*C+8)*(2*Λ+1)^3≤1300*C*Λ^4 := by
      calc
        _ ≤ 2*(24*C)*(27*Λ^3) := mul_le_mul (by linarith [hC.Cpos]) hp (by positivity) (by positivity)
        _ = 1296*C*Λ^3 := by ring
        _ ≤ 1296*C*Λ^4 := mul_le_mul_of_nonneg_left hp' (by positivity)
        _ ≤ _ := by nlinarith only [show 0≤C*Λ^4 by positivity]
    exact h.trans (by
      have hh := mul_le_mul_of_nonneg_right hcoef (mul_nonneg hW hB)
      nlinarith only [hh])

end ChaosF.Proofs
