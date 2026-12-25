module

public import ChaosF.Section7.Proofs.SignedSupport
public import ChaosF.Section7.Proofs.SignedIncrRestoreScales
public import ChaosF.Section7.Proofs.SignedIncrRestoreProbeRows

@[expose] public section
namespace ChaosF.S7
open Set S6 ChaosF.Proofs

/-- Only the order-zero suffix shift is needed to discard nonvisits. -/
theorem signed_support_from_rows (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ)
    (χ : ℝ → ℝ) (A : ℝ) (hA : 20 ≤ A) (Cl : ℝ) (ml : ℕ) :
    SignedSupportInput P Bs T pad Cf cf χ A Cl ml := by
  intro C m
  let Q := 216*max 0 (Bs 1)*(1+Real.exp (max 1 Cf))
  let K := 2*(1+Q+(1+Real.exp (max 1 Cf)))
  have hQ : 0 ≤ Q := by unfold Q; positivity
  obtain ⟨Nq,hq⟩ := signed_incr_suffix_scales K 0
  obtain ⟨Na,ha⟩ := signed_incr_absolute_scales
  obtain ⟨Ne,he⟩ := cap_scales Cf
  obtain ⟨Nb,hb⟩ := signed_restore_budget_small C 1 m one_pos
  obtain ⟨Nx,hx⟩ := nc_small_scales Cf
  obtain ⟨N₁,h₁⟩ := RepulsiveChaos.rpow_threshold_nat 0.200388 (4*Cf) (by norm_num)
  obtain ⟨N₂,h₂⟩ := RepulsiveChaos.rpow_threshold_nat 0.311725 8 (by norm_num)
  refine ⟨max Nq (max Na (max Ne (max Nb (max Nx (max N₁ N₂))))),?_⟩
  intro F N L hN h hL Zh S hS ξ hξ i hi j hj hij hNot
  have hF : F.P.Ok := h.prof.symm ▸ hP
  obtain ⟨hRτ,hΓ,hf,hy,hu,hVU,hρ⟩ := ha N (by omega) h.two
  obtain ⟨hε,_,hR,hτ,hb',hερ,_,_,_⟩ := he N (by omega) F.E.β h.env.beta
  have hN' : 1 ≤ N := by have := h.two; omega
  have hN₀ : (0:ℝ) < N := by exact_mod_cast (show 0<N by omega)
  have hτsmall : Cf*scTau N^2 ≤ 1/4 := by
    have hτ' : scTau N = (N:ℝ)^(-0.100194:ℝ) := by norm_num [scTau,powScale,eta]
    rw [hτ',←Real.rpow_mul_natCast hN₀.le]
    have hsmall := mul_le_mul_of_nonneg_right (h₁ N (by omega))
      (show 0 ≤ (N:ℝ)^(-0.200388:ℝ) by positivity)
    change 4*Cf*(N:ℝ)^(-0.200388:ℝ) ≤ (N:ℝ)^(0.200388:ℝ)*(N:ℝ)^(-0.200388:ℝ) at hsmall
    rw [←Real.rpow_add hN₀,show (0.200388:ℝ) + -0.200388 = 0 by norm_num,Real.rpow_zero] at hsmall
    norm_num
    linarith
  have hslow : 4*(scRf N/scTau N) ≤ scBf N/2 := by
    have hτ' : scTau N = (N:ℝ)^(-0.100194:ℝ) := by norm_num [scTau,powScale,eta]
    have hR' : scRf N = (N:ℝ)^(-0.501919:ℝ) := by norm_num [scRf,powScale,eta]
    have hb' : scBf N = (N:ℝ)^(-0.09:ℝ) := by norm_num [scBf,powScale,eta]
    rw [hR',hτ',hb',←Real.rpow_sub hN₀]
    have hh := mul_le_mul_of_nonneg_right (h₂ N (by omega))
      (show 0 ≤ (N:ℝ)^(-0.401725:ℝ) by positivity)
    change 8*(N:ℝ)^(-0.401725:ℝ) ≤ (N:ℝ)^(0.311725:ℝ)*(N:ℝ)^(-0.401725:ℝ) at hh
    rw [←Real.rpow_add hN₀] at hh
    norm_num at hh ⊢
    linarith
  refine signed_noncandidate_zero F L h.env h.ok hF hL.1 hA hN' hτsmall hslow
    (hρ.trans (by linarith)) hερ χ Zh ξ hξ i j hij.ne hNot ?_
  intro hm t ht
  have hsmall : K*(scTau N*T0 L) ≤ scRf N/16 := by
    simpa only [pow_zero,mul_one] using (hq N (by omega) L hL.2.1).1
  have hT : 0 ≤ scTau N*T0 L := by unfold T0 scGam powScale Restart.sq; positivity
  have hK : 2*(1+Real.exp (max 1 Cf))*scTau N*T0 L ≤ scRf N := by
    have hh := mul_le_mul_of_nonneg_right (show 2*(1+Real.exp (max 1 Cf)) ≤ K by unfold K; linarith)
      hT
    rw [←mul_assoc] at hh
    exact hh.trans (hsmall.trans (by linarith))
  have hexp := (hx N (by omega)).1
  have hshift := (signed_incr_Q_row_bound L χ P Bs T pad Cf cf h hF hL.1 hL.2.1
    Zh ξ ξ hξ hξ hexp hΓ hK i j hm t ht).2.2
  have hrow := signed_restore_probe_row_sum L Zh ξ P Bs T pad Cf cf A (C*logScale N^m)
    h hF hL.1 S hS i j hi hj hexp hξ hR hτ hf hy hu hm
  let M : Fin 1 → Fin N × Fin N := fun _ => (i,j)
  have hbudget := (signed_restore_dpair_row (F:=F) L χ Zh M 0)
  dsimp [M] at hbudget
  have hD := hbudget.trans (mul_le_of_le_one_right (by positivity : 0 ≤ 2*(scTau N*T0 L))
    (hrow.trans (hb N (by omega) h.two)))
  refine hshift.trans ((mul_le_mul_of_nonneg_left hD hQ).trans ?_)
  have hK' := (mul_le_mul_of_nonneg_right (show 2*Q ≤ K by unfold K; linarith [Real.exp_pos (max 1 Cf)]) hT).trans hsmall
  exact (by convert hK' using 1 <;> ring : _ ≤ scRf N/16).trans (by linarith)

end ChaosF.S7
