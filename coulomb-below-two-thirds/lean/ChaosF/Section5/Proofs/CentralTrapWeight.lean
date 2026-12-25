module
public import ChaosF.Section5.Proofs.CentralTrapCubic
public import ChaosF.Section5.Proofs.CentralClipDataConcrete

@[expose] public section
namespace ChaosF.Proofs
open S5

noncomputable def centralTrapWeight (χ : ℝ→ℝ) (x : Phase×Phase) : ℝ :=
    (1-theta χ 1 x.1)*(1-theta χ 1 x.2)

theorem central_trap_weight_range {χ : ℝ→ℝ} {C : ℝ}
    (h : CentralClipData (theta χ 1) (fun x => (clipPhi χ 1 x).1) C) (x : Phase×Phase) :
    0≤centralTrapWeight χ x ∧ centralTrapWeight χ x≤1 := by
  have h1 := h.θrange x.1
  have h2 := h.θrange x.2
  unfold centralTrapWeight
  exact ⟨mul_nonneg (by linarith) (by linarith),
    (mul_le_of_le_one_right (by linarith : 0≤1-theta χ 1 x.1) (by linarith : 1-theta χ 1 x.2≤1)).trans (by linarith)⟩

theorem central_trap_weight_outer {χ : ℝ→ℝ} (hχ : RadialCutoff χ) (x : Phase×Phase) (hx : 2≤‖x‖) :
    centralTrapWeight χ x=0 := by
  rw [Prod.norm_def] at hx
  rcases le_max_iff.mp hx with h|h
  · simp [centralTrapWeight,theta,central_chic_outer hχ x.1 h]
  · simp [centralTrapWeight,theta,central_chic_outer hχ x.2 h]

theorem central_trap_weight_lip {χ : ℝ→ℝ} {C : ℝ}
    (h : CentralClipData (theta χ 1) (fun x => (clipPhi χ 1 x).1) C) (x y : Phase×Phase) :
    |centralTrapWeight χ x-centralTrapWeight χ y|≤2*C*centralCapNorm (x-y) := by
  let θ := theta χ 1
  have hC : 0≤C := zero_le_one.trans h.Cpos
  have h1 := h.θlip x.1 y.1
  have h2 := h.θlip x.2 y.2
  have hl (v : Phase×Phase) : 0≤1-θ v.1 ∧ 1-θ v.1≤1 ∧ 0≤1-θ v.2 ∧ 1-θ v.2≤1 := by
    have h₁ := h.θrange v.1
    have h₂ := h.θrange v.2
    exact ⟨by linarith [h₁.2],by linarith [h₁.1],by linarith [h₂.2],by linarith [h₂.1]⟩
  change |(1-θ x.1)*(1-θ x.2)-(1-θ y.1)*(1-θ y.2)|≤_
  rw [show (1-θ x.1)*(1-θ x.2)-(1-θ y.1)*(1-θ y.2)=
    (θ y.1-θ x.1)*(1-θ x.2)+(1-θ y.1)*(θ y.2-θ x.2) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg (hl x).2.2.1,abs_of_nonneg (hl y).1,
    abs_sub_comm (θ y.1) (θ x.1),abs_sub_comm (θ y.2) (θ x.2)]
  have hb₁ := mul_le_of_le_one_right (abs_nonneg (θ x.1-θ y.1)) (hl x).2.2.2
  have hb₂ := mul_le_of_le_one_left (abs_nonneg (θ x.2-θ y.2)) (hl y).2.1
  have hcap₁ : centralCapNorm (x.1-y.1)≤centralCapNorm (x-y) := min_le_min le_rfl (norm_fst_le (x-y))
  have hcap₂ : centralCapNorm (x.2-y.2)≤centralCapNorm (x-y) := min_le_min le_rfl (norm_snd_le (x-y))
  linarith only [hb₁,hb₂,h1.trans (mul_le_mul_of_nonneg_left hcap₁ hC),h2.trans (mul_le_mul_of_nonneg_left hcap₂ hC)]

noncomputable def centralNormTrap (χ : ℝ→ℝ) (F : Phase×Phase→ℝ) (x : Phase×Phase) : ℝ :=
    centralTrapWeight χ x*centralRawTrap F x

theorem central_norm_trap_eq (χ : ℝ→ℝ) (F : Phase×Phase→ℝ) (x : Phase×Phase) :
    centralNormTrap χ F x=trap χ 1 F x.1 x.2 := by rfl

theorem central_norm_trap_cubic {χ : ℝ→ℝ} (hχ : RadialCutoff χ) {C : ℝ}
    (h : CentralClipData (theta χ 1) (fun x => (clipPhi χ 1 x).1) C)
    (F : Phase×Phase→ℝ) (hF : ContDiff ℝ 3 F) {W : ℝ} (hW : 0≤W)
    (h3 : ∀ x,‖x‖≤2→‖iteratedFDeriv ℝ 3 F x‖≤W) (x : Phase×Phase) :
    |centralNormTrap χ F x|≤4*W*(centralCapNorm x)^3 := by
  unfold centralNormTrap
  by_cases hx : 2≤‖x‖
  · rw [central_trap_weight_outer hχ x hx,zero_mul,abs_zero]
    positivity [central_cap_nonneg x]
  have hr := central_trap_weight_range h x
  rw [abs_mul,abs_of_nonneg hr.1]
  apply (mul_le_of_le_one_left (abs_nonneg _) hr.2).trans
  apply (central_raw_trap_cubic F hF hW h3 x (le_of_not_ge hx)).trans
  unfold centralCapNorm
  by_cases hx1 : ‖x‖≤1
  · rw [min_eq_right hx1]
    nlinarith only [show 0≤W*‖x‖^3 by positivity]
  rw [min_eq_left (le_of_not_ge hx1),one_pow,mul_one]
  have hp := pow_le_pow_left₀ (norm_nonneg x) (le_of_not_ge hx) 3
  have hm := mul_le_mul_of_nonneg_left hp hW
  nlinarith only [hm]

end ChaosF.Proofs
