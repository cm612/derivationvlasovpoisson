module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section
namespace RieszChaos.ProofsB

open Filter Asymptotics

private theorem varSup_log_scale {c : ℝ} (hc : 0 < c) :
    ∀ᶠ x : ℝ in atTop, Real.log x ≤ c * (x / Real.log (2 + x)) := by
  have h := (isLittleO_log_rpow_rpow_atTop (2 : ℝ) (show (0 : ℝ) < 1 by norm_num)).bound
    (half_pos hc)
  filter_upwards [h, eventually_ge_atTop (2 : ℝ)] with x hx hx₂
  have hx₀ : 0 ≤ x := by linarith
  have hl : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hden : 0 < Real.log (2+x) := Real.log_pos (by linarith)
  have hsq : Real.log x ^ 2 ≤ c / 2 * x := by
    simpa only [Real.rpow_two, Real.rpow_one, Real.norm_eq_abs,
      abs_of_nonneg (sq_nonneg (Real.log x)), abs_of_nonneg hx₀] using hx
  have hden₂ : Real.log (2+x) ≤ 2*Real.log x := by
    have hpow : 2+x ≤ x^2 := by nlinarith [sq_nonneg (x-2)]
    calc
      _ ≤ Real.log (x^2) := Real.log_le_log (by linarith) hpow
      _ = _ := by rw [Real.log_pow]; norm_num
  rw [←mul_div_assoc]
  apply (le_div_iff₀ hden).2
  calc
    _ ≤ Real.log x * (2*Real.log x) := mul_le_mul_of_nonneg_left hden₂ hl
    _ = 2*(Real.log x)^2 := by ring
    _ ≤ c*x := by linarith

theorem varSup_L_tendsto :
    Tendsto (fun N : ℕ => Real.log (N:ℝ) / Real.log (2 + Real.log (N:ℝ))) atTop atTop := by
  have h : Tendsto (fun N : ℕ => Real.log (N:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [h.eventually (varSup_log_scale (c:=1) one_pos),
    (Real.tendsto_log_atTop.comp h).eventually (eventually_ge_atTop b)] with N hN hNb
  exact hNb.trans (by simpa only [one_mul, Function.comp_apply] using hN)

theorem varSup_log_littleO {c : ℝ} (hc : 0 < c) :
    (fun N : ℕ => Real.log (N:ℝ)) =o[atTop]
      (fun N : ℕ => Real.exp (c * (Real.log (N:ℝ) / Real.log (2 + Real.log (N:ℝ))))) := by
  let L : ℕ → ℝ := fun N => Real.log (N:ℝ) / Real.log (2 + Real.log (N:ℝ))
  have hlog : Tendsto (fun N : ℕ => Real.log (N:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hL : Tendsto (fun N => (c/2)*L N) atTop atTop :=
    varSup_L_tendsto.const_mul_atTop (half_pos hc)
  apply isLittleO_iff.mpr
  intro δ hδ
  filter_upwards [hlog.eventually (eventually_ge_atTop (2:ℝ)),
    hlog.eventually (varSup_log_scale (half_pos hc)),
    hL.eventually (eventually_ge_atTop (Real.log (1/δ)))] with N hN hsmall hlarge
  change ‖Real.log (N:ℝ)‖ ≤ δ * ‖Real.exp (c*L N)‖
  rw [Real.norm_of_nonneg (by linarith : 0 ≤ Real.log (N:ℝ)),
    Real.norm_of_nonneg (Real.exp_nonneg _)]
  have he : 1 ≤ δ * Real.exp ((c/2)*L N) := by
    have ht := (Real.log_le_iff_le_exp (one_div_pos.mpr hδ)).mp hlarge
    rw [div_le_iff₀ hδ] at ht
    rwa [mul_comm] at ht
  calc
    _ ≤ Real.exp ((c/2)*L N) :=
      (Real.log_le_iff_le_exp (by linarith : 0 < Real.log (N:ℝ))).mp hsmall
    _ ≤ (δ * Real.exp ((c/2)*L N))*Real.exp ((c/2)*L N) :=
      le_mul_of_one_le_left (Real.exp_nonneg _) he
    _ = _ := by rw [mul_assoc,←Real.exp_add]; congr 2; ring

theorem varSup_scale {c d A B : ℝ} (hc : 0 < c) (hd : c < d) (hA : 0 < A) (hB : 0 < B) :
    ∀ᶠ N : ℕ in atTop,
      let L := Real.log (N:ℝ) / Real.log (2 + Real.log (N:ℝ))
      A * (N:ℝ) * Real.exp (11 * Real.exp (c*L)) * Real.exp (-B * Real.exp (d*L)) ≤
        ((N:ℝ)^2)⁻¹ := by
  let L : ℕ → ℝ := fun N => Real.log (N:ℝ) / Real.log (2 + Real.log (N:ℝ))
  let K : ℝ := 14 + |Real.log A|
  have hK : 0 < K := by unfold K; positivity
  have hlog : Tendsto (fun N : ℕ => Real.log (N:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hgap : Tendsto (fun N => (d-c)*L N) atTop atTop :=
    varSup_L_tendsto.const_mul_atTop (sub_pos.mpr hd)
  filter_upwards [eventually_ge_atTop (2 : ℕ), (varSup_log_littleO hc).bound one_pos,
    hlog.eventually (eventually_ge_atTop (2 : ℝ)),
    varSup_L_tendsto.eventually (eventually_ge_atTop (0 : ℝ)),
    hgap.eventually (eventually_ge_atTop (Real.log (K/B)))] with N hN h₁ h₂ h₃ h₄
  change 0 ≤ L N at h₃
  have hn : 0 < (N:ℝ) := Nat.cast_pos.mpr (by omega)
  have hsmall : Real.log (N:ℝ) ≤ Real.exp (c*L N) := by
    simpa only [Real.norm_of_nonneg (by linarith : 0 ≤ Real.log (N:ℝ)),
      Real.norm_of_nonneg (Real.exp_nonneg _), one_mul, L] using h₁
  have hexp : 1 ≤ Real.exp (c*L N) := Real.one_le_exp (mul_nonneg hc.le h₃)
  have hlarge : K ≤ B * Real.exp ((d-c)*L N) := by
    have he := (Real.log_le_iff_le_exp (div_pos hK hB)).mp h₄
    simpa [mul_comm] using (div_le_iff₀ hB).mp he
  have hbudget : 3*Real.log (N:ℝ) + Real.log A + 11*Real.exp (c*L N) ≤ B*Real.exp (d*L N) := by
    calc
      _ ≤ K*Real.exp (c*L N) := by
        have ht := mul_le_mul_of_nonneg_left hexp (abs_nonneg (Real.log A))
        unfold K
        nlinarith only [hsmall, ht, le_abs_self (Real.log A)]
      _ ≤ (B * Real.exp ((d-c)*L N))*Real.exp (c*L N) :=
        mul_le_mul_of_nonneg_right hlarge (Real.exp_nonneg _)
      _ = _ := by rw [mul_assoc,←Real.exp_add]; congr 2; ring
  change A*(N:ℝ)*Real.exp (11*Real.exp (c*L N))*Real.exp (-B*Real.exp (d*L N)) ≤ _
  rw [←one_div]
  apply (le_div_iff₀ (sq_pos_of_pos hn)).mpr
  rw [← Real.exp_log hA, ← Real.exp_log hn, ← Real.exp_natCast_mul]
  simp only [←Real.exp_add]
  rw [←Real.exp_zero]
  apply Real.exp_le_exp.mpr
  push_cast
  linarith only [hbudget]

end RieszChaos.ProofsB
