module
public import ChaosF.Section5.Proofs.CentralTrapWeight

@[expose] public section
namespace ChaosF.Proofs
open S5

/-- Cap-scale secant with the derivative's quadratic smallness.
The transition region is included; if one endpoint lies outside
the support, use the variation of the cutoff and not the raw jet
at that endpoint. -/
theorem central_norm_trap_secant {χ : ℝ→ℝ} (hχ : RadialCutoff χ) {C : ℝ}
    (h : CentralClipData (theta χ 1) (fun x => (clipPhi χ 1 x).1) C)
    (F : Phase×Phase→ℝ) (hF : ContDiff ℝ 3 F) {W : ℝ} (hW : 0≤W)
    (h3 : ∀ x,‖x‖≤2→‖iteratedFDeriv ℝ 3 F x‖≤W) (x y : Phase×Phase) :
    |centralNormTrap χ F x-centralNormTrap χ F y|≤
      (16*C+8)*W*(max (centralCapNorm x) (centralCapNorm y))^2*centralCapNorm (x-y) := by
  let M := max (centralCapNorm x) (centralCapNorm y)
  have hM : 0≤M := (central_cap_nonneg x).trans (le_max_left _ _)
  have hM1 : M≤1 := max_le (central_cap_le_one x) (central_cap_le_one y)
  have hC0 : 0≤C := zero_le_one.trans h.Cpos
  have hc (z : Phase×Phase) (hz : centralCapNorm z≤M) : |centralNormTrap χ F z|≤4*W*M^2 :=
    (central_norm_trap_cubic hχ h F hF hW h3 z).trans (by
      have hp := pow_le_pow_left₀ (central_cap_nonneg z) hz 3
      have hm := pow_le_pow_left₀ hM hM1 1
      calc
        _ ≤ 4*W*M^3 := mul_le_mul_of_nonneg_left hp (by positivity)
        _ = 4*W*M^2*M := by ring
        _ ≤ _ := mul_le_of_le_one_right (by positivity) hM1)
  by_cases hd : 1≤‖x-y‖
  · have hb := (abs_sub (centralNormTrap χ F x) (centralNormTrap χ F y)).trans
      (add_le_add (hc x (le_max_left _ _)) (hc y (le_max_right _ _)))
    change _≤(16*C+8)*W*M^2*centralCapNorm (x-y)
    rw [centralCapNorm,min_eq_left hd,mul_one]
    refine hb.trans ?_
    nlinarith only [show 0≤C*W*M^2 by positivity]
  have hdc : centralCapNorm (x-y)=‖x-y‖ := min_eq_right (le_of_not_ge hd)
  have hraw (z : Phase×Phase) (hz : ‖z‖≤2) (hzM : centralCapNorm z≤M) :
      |centralRawTrap F z|≤4*W*M^2 := by
    have hz' : ‖z‖≤2*M := by
      unfold centralCapNorm at hzM
      by_cases hz1 : ‖z‖≤1
      · rw [min_eq_right hz1] at hzM; linarith
      · rw [min_eq_left (le_of_not_ge hz1)] at hzM; linarith
    apply (central_raw_trap_cubic F hF hW h3 z hz).trans
    have hp := pow_le_pow_left₀ (norm_nonneg z) hz' 3
    have hm := mul_le_mul_of_nonneg_left hp hW
    calc
      _ ≤ 4*W*M^3 := by nlinarith only [hm]
      _ = 4*W*M^2*M := by ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) hM1
  have hout (x y : Phase×Phase) (hxy : 2≤‖x‖) (hy : ‖y‖≤2)
      (hyM : centralCapNorm y≤M) :
      |centralNormTrap χ F x-centralNormTrap χ F y|≤8*C*W*M^2*centralCapNorm (x-y) := by
    have he := central_trap_weight_outer hχ x hxy
    have hl := central_trap_weight_lip h x y
    rw [he,zero_sub,abs_neg] at hl
    unfold centralNormTrap
    rw [he,zero_mul,zero_sub,abs_neg,abs_mul]
    exact (mul_le_mul hl (hraw y hy hyM) (abs_nonneg _) (by positivity [central_cap_nonneg (x-y)])).trans_eq (by ring)
  change _≤(16*C+8)*W*M^2*centralCapNorm (x-y)
  by_cases hx : 2≤‖x‖
  · by_cases hy : 2≤‖y‖
    · simp [centralNormTrap,central_trap_weight_outer hχ x hx,central_trap_weight_outer hχ y hy]
      positivity [central_cap_nonneg (x-y)]
    exact (hout x y hx (le_of_not_ge hy) (le_max_right _ _)).trans (by
      have hp : 0≤W*M^2*centralCapNorm (x-y) := by positivity [central_cap_nonneg (x-y)]
      have hm := mul_le_mul_of_nonneg_right (show 8*C≤16*C+8 by linarith) hp
      nlinarith only [hm])
  by_cases hy : 2≤‖y‖
  · have hrev := hout y x hy (le_of_not_ge hx) (le_max_left _ _)
    have heq : centralCapNorm (y-x)=centralCapNorm (x-y) := by unfold centralCapNorm; rw [norm_sub_rev]
    rw [abs_sub_comm,heq] at hrev
    exact hrev.trans (by
      have hp : 0≤W*M^2*centralCapNorm (x-y) := by positivity [central_cap_nonneg (x-y)]
      have hm := mul_le_mul_of_nonneg_right (show 8*C≤16*C+8 by linarith) hp
      nlinarith only [hm])
  -- Both endpoints are within the ball supporting the cutoff.
  have hx' := le_of_not_ge hx
  have hy' := le_of_not_ge hy
  have hnorm (z : Phase×Phase) (hz : ‖z‖≤2) (hzM : centralCapNorm z≤M) : ‖z‖≤2*M := by
    unfold centralCapNorm at hzM
    by_cases hh : ‖z‖≤1
    · rw [min_eq_right hh] at hzM; linarith
    · rw [min_eq_left (le_of_not_ge hh)] at hzM; linarith
  let R := max ‖x‖ ‖y‖
  have hR : 0≤R := (norm_nonneg x).trans (le_max_left _ _)
  have hR2 : R≤2 := max_le hx' hy'
  have hRM : R≤2*M := max_le (hnorm x hx' (le_max_left _ _)) (hnorm y hy' (le_max_right _ _))
  have hrawLip := central_raw_trap_lip F hF hW hR (fun z hz=>h3 z (hz.trans hR2))
    x y (le_max_left _ _) (le_max_right _ _)
  have hp := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR hRM 2) hW) (norm_nonneg (x-y))
  have hrawLip' : |centralRawTrap F x-centralRawTrap F y|≤2*W*M^2*centralCapNorm (x-y) := by
    rw [hdc]; nlinarith only [hrawLip,hp]
  unfold centralNormTrap
  rw [show centralTrapWeight χ x*centralRawTrap F x-centralTrapWeight χ y*centralRawTrap F y =
    (centralTrapWeight χ x-centralTrapWeight χ y)*centralRawTrap F x+
      centralTrapWeight χ y*(centralRawTrap F x-centralRawTrap F y) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg (central_trap_weight_range h y).1]
  have hh₁ := mul_le_mul (central_trap_weight_lip h x y) (hraw x hx' (le_max_left _ _))
    (abs_nonneg _) (by positivity [central_cap_nonneg (x-y)])
  have hh₂ := mul_le_of_le_one_left (abs_nonneg (centralRawTrap F x-centralRawTrap F y)) (central_trap_weight_range h y).2
  nlinarith only [hh₁,hh₂,hrawLip',show 0≤C*W*M^2*centralCapNorm (x-y) by positivity [central_cap_nonneg (x-y)],
    show 0≤W*M^2*centralCapNorm (x-y) by positivity [central_cap_nonneg (x-y)]]

end ChaosF.Proofs
