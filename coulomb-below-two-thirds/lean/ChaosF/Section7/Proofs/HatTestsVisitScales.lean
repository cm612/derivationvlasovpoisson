module

public import ChaosF.Section7.Proofs.SignedIncrSuffixScales
public import ChaosF.Section7.Proofs.QDerivativeFinal
public import ChaosF.Section7.Proofs.ArrProbeScales

/-! # Uniform outer scales for the translated visit estimates -/

@[expose] public section
namespace ChaosF.Proofs
open Set Filter S6 S7

/-- The one row threshold, two correction budgets, and fixed-time
smallness fit simultaneously, with the same logarithmic allowance
as the coarse survivor. -/
theorem hat_tests_outer_budgets (Cf κ K Bc : ℝ) (hCf : 0 ≤ Cf) (hκ : 0 < κ)
    (Bs : ℕ → ℝ) (m : ℕ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, 2 ≤ N → ∀ L : Restart N, L.Outer →
      let K₀ := (250000/gz 2 N)*(Bc*logScale N^m)
      let C := 216*max 0 (Bs 1)*(1+Real.exp (max 1 Cf))
      K₀ ≤ 1 ∧ (4320*max 0 (Bs 1))*K₀ ≤ 1/4 ∧
      2*κ*scRho N ≤ scRf N/2 ∧
      2*K*scTau N*T0 L ≤ scRf N ∧
      2*(1+Real.exp (max 1 Cf))*scTau N*T0 L ≤ scRf N ∧
      C*2*(scTau N*T0 L) ≤ scRf N/2 ∧ C*2*T0 L ≤ scBf N/4 ∧
      20*scRf N ≤ scTau N*(5*(scBf N/4)) := by
  let C := 216*max 0 (Bs 1)*(1+Real.exp (max 1 Cf))
  let P := 2*|K|+2*(1+Real.exp (max 1 Cf))+2*C
  let J := 250000*|Bc| *(1+4320*max 0 (Bs 1))
  have hC : 0 ≤ C := by unfold C; positivity
  obtain ⟨N₁,h₁⟩ := signed_incr_suffix_scales P 0
  obtain ⟨N₂,h₂⟩ := arr_probe_scales Cf (4*κ) (by positivity) Bs
  obtain ⟨N₃,h₃⟩ := q_derivative_row_scale Bc m
  obtain ⟨N₄,h₄⟩ := eventually_atTop.mp
    (RepulsiveChaos.StepRest.logPow_rpow_small J (eta/50) (1/4) 0 (by norm_num [eta]) (by norm_num))
  obtain ⟨N₅,h₅⟩ := pth_work_scales Cf
  refine ⟨N₁+N₂+N₃+N₄+N₅, ?_⟩
  intro N hN hN₂ L hL K₀ C'
  have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hτ : 0 < scTau N := Real.rpow_pos_of_pos hn _
  have hR : 0 < scRf N := Real.rpow_pos_of_pos hn _
  have hb : 0 < scBf N := Real.rpow_pos_of_pos hn _
  have hT : 0 ≤ T0 L := by unfold T0 scGam powScale Restart.sq; positivity
  have hτT : 0 ≤ scTau N*T0 L := mul_nonneg hτ.le hT
  have ha : 0 ≤ 4320*max 0 (Bs 1) := by positivity
  have hgz : 0 ≤ gz (-1) N := Real.rpow_nonneg hn.le _
  have hv : J*gz (-1) N ≤ 1/4 := by
    have H := h₄ N (by omega)
    simpa [gz] using H
  have hK : K₀ ≤ 250000*|Bc| *gz (-1) N := h₃ N (by omega) hN₂
  have hK' : 250000*|Bc| *gz (-1) N ≤ 1/4 := by
    have H : 0 ≤ 250000*|Bc| *(4320*max 0 (Bs 1))*gz (-1) N := by positivity
    unfold J at hv
    linarith
  have hrow : (4320*max 0 (Bs 1))*K₀ ≤ 1/4 := by
    refine (mul_le_mul_of_nonneg_left hK ha).trans ?_
    have H : 0 ≤ 250000*|Bc| *gz (-1) N := by positivity
    unfold J at hv
    linarith
  have H := h₁ N (by omega) L hL
  simp only [pow_zero,mul_one] at H
  have hP₁ : 2*K ≤ P := by unfold P; linarith [le_abs_self K,Real.exp_pos (max 1 Cf)]
  have hP₂ : 2*(1+Real.exp (max 1 Cf)) ≤ P := by unfold P; linarith [abs_nonneg K]
  have hP₃ : C'*2 ≤ P := by change C*2 ≤ P; unfold P; linarith [abs_nonneg K, Real.exp_pos (max 1 Cf)]
  have hradius := (h₂ N (by omega) hN₂).2.2.1
  have hspeed := (h₅ N (by omega) hN₂).1
  have hCτ : 0 ≤ 2*Cf*scTau N := by positivity
  have hratio : scRf N / scTau N ≤ 5*(scBf N/4)/20 := by linarith
  have hsize := (div_le_iff₀ hτ).mp hratio
  refine ⟨hK.trans (hK'.trans (by norm_num)),hrow,by linarith [hradius],?_,?_,?_,?_,?_⟩
  · nlinarith [((mul_le_mul_of_nonneg_right hP₁ hτT).trans H.1)]
  · nlinarith [((mul_le_mul_of_nonneg_right hP₂ hτT).trans H.1)]
  · exact ((mul_le_mul_of_nonneg_right hP₃ hτT).trans H.1).trans (by linarith)
  · exact ((mul_le_mul_of_nonneg_right hP₃ hT).trans H.2.1).trans (by linarith)
  · nlinarith [hsize]

end ChaosF.Proofs
