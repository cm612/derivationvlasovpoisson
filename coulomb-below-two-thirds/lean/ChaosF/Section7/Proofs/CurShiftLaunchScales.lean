module
public import ChaosF.Section7.Proofs.CurShiftExtraScales
public import ChaosF.Section7.Proofs.CurShiftFastScales
public import ChaosF.Section7.Proofs.PthMultTubeScale
public import ChaosF.Section7.Proofs.PthScales
public import ChaosF.Section6.Proofs.ProbeNearIdentity
public import ChaosF.Section7.Proofs.CurShiftTrimNumerics
public import RepulsiveChaos.Step.Rest.Scales

@[expose] public section
namespace ChaosF.Proofs
open S6 S7 Filter
set_option backward.isDefEq.respectTransparency false

/-- Eventual uniform launch margins needed in the current-shift proof. -/
theorem cur_shift_launch_scales (Cf pad : ℝ) (hp : 0<pad) (Bs : ℕ→ℝ) :
    ∃ N₀ : ℕ,∀ N≥N₀,∀ β,BetaRange β→
      3≤N ∧ 0<coreRadius β N ∧ coreRadius β N≤scRho N ∧
      Real.exp (max 1 Cf*scTau N)≤2 ∧
      4*scTau N+2*((8748*max 0 (Bs 1)+364)/gz 1 N+6*Cf*scTau N^2)≤1/4 ∧
      2*Cf*scTau N≤scBf N/8 ∧ 2*Cf*scTau N+2*(scRf N/scTau N)≤scBf N/4 ∧
      2*scRho N≤scRf N ∧ 16*scRf N≤scBf N ∧
      2*scTau N≤1/2 ∧ scTau N≤pad/2 ∧ Cf*scTau N^2≤1/16 ∧
      scRf N≤scTau N ∧ 64*scRf N*GG N≤scTau N ∧
      4*scRf N≤2*scYf N ∧ 4*scRf N≤2*scYv N ∧ 4*scRf N≤2*scUv N ∧
      logScale N≤likelihoodScale N ∧
      ∀ L : Restart N,L.InnerL→
        0<rCur L ∧ rCur L≤1 ∧ rCur L<dPlus L.I.h N ∧
        32*scRf N≤rCur L ∧ coreRadius β N≤rCur L/16 ∧
        scRf N≤L.I.h ∧ scRf N≤L.I.h*scBf N/8 ∧ 0<L.I.h ∧ L.I.h≤1 := by
  obtain ⟨N₁,h₁⟩ := cur_shift_extra_scales Cf pad hp
  obtain ⟨N₂,h₂⟩ := cur_shift_fast_scales Cf
  obtain ⟨N₃,h₃⟩ := cap_scales Cf
  obtain ⟨N₄,h₄⟩ := probe_scales Cf 2 (by norm_num) Bs
  obtain ⟨N₅,h₅⟩ := pth_mult_tube_scales Cf
  obtain ⟨N₆,h₆⟩ := pth_scale_small
  obtain ⟨N₇,h₇⟩ := cap_small_power (411919*eta) (1/16) (by norm_num [eta]) (by norm_num)
  obtain ⟨N₈,h₈⟩ := eventually_atTop.mp (RepulsiveChaos.StepRest.logPow_rpow_small 1 (100315*eta) 1 1 (by norm_num [eta]) (by norm_num))
  refine ⟨N₁+N₂+N₃+N₄+N₅+N₆+N₇+N₈+3,?_⟩
  intro N hN β hβ
  have hN₂ : 2≤N := by omega
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hn' : 1≤(N:ℝ) := by exact_mod_cast (show 1≤N by omega)
  obtain ⟨hRr,hεr,hhR,hv,hρ,hτ,hpad,hsmallτ⟩ := h₁ N (by omega) hN₂ β hβ
  obtain ⟨hsv,hs⟩ := h₂ N (by omega)
  obtain ⟨hε,hρ0,hR,hτ0,hb,hερ,_,_,_⟩ := h₃ N (by omega) β hβ
  obtain ⟨hexp,hsmall,_,_⟩ := h₄ N (by omega) hN₂
  obtain ⟨hRτ',hτ',_,hG,_,_⟩ := h₅ N (by omega) hN₂
  obtain ⟨hf,hy,hu⟩ := h₆ N (by omega)
  have hspace : 16*scRf N≤scBf N := by
    have he : scRf N/scBf N=(N:ℝ)^(-(411919*eta)) := by
      unfold scRf scBf powScale
      rw [←Real.rpow_sub hn]
      congr 1
      norm_num [eta]
    have H := (div_le_iff₀ hb).mp (he.symm ▸ h₇ N (by omega))
    linarith
  have hRτ : scRf N≤scTau N := by linarith
  have hGτ : 64*scRf N*GG N≤scTau N := by
    have hG' := hG.trans (pow_le_pow_left₀ (Real.rpow_nonneg hn.le _) hτ' 2)
    have H : 256*scRf N*GG N≤scTau N := (le_of_mul_le_mul_left (by nlinarith only [hG']) hτ0)
    have hGG : 0≤GG N := by unfold GG gg gz charge; positivity
    nlinarith [mul_nonneg hR.le hGG]
  have hlog : logScale N≤likelihoodScale N := by
    have h := h₈ N (by omega)
    change 1*logScale N^1*(N:ℝ)^(-(100315*eta))≤1 at h
    rw [one_mul,pow_one,Real.rpow_neg hn.le,←div_eq_mul_inv] at h
    exact (div_le_one (Real.rpow_pos_of_pos hn _)).mp h
  refine ⟨by omega,hε,hερ,hexp,hsmall,hsv,hs,hρ,hspace,hτ,hpad,hsmallτ,hRτ,hGτ,hf,hy,hu,hlog,?_⟩
  intro L hI
  obtain ⟨hr,_⟩ := cur_scales_exact hN₂ L hI
  have hr0 : 0<rCur L := by rw [hr]; exact Real.rpow_pos_of_pos hn _
  have hr1 : rCur L≤1 := by rw [hr]; exact Real.rpow_le_one_of_one_le_of_nonpos hn' (by norm_num [eta])
  have hh : 0<L.I.h := by rw [hI.1]; exact Real.rpow_pos_of_pos hn _
  have hd : 0<dPlus L.I.h N := Real.rpow_pos_of_pos (mul_pos hn hh) _
  have hrd : rCur L<dPlus L.I.h N := by
    unfold rCur
    exact mul_lt_of_lt_one_right hd (Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast (show 1<N by omega)) (by norm_num [powScale,eta]))
  refine ⟨hr0,hr1,hrd,hr.symm ▸ hRr,hr.symm ▸ hεr,hI.1.symm ▸ hhR,?_,hh,?_⟩
  · rw [hI.1]
    exact hv
  · rw [hI.1]
    exact Real.rpow_le_one_of_one_le_of_nonpos hn' (by norm_num [scH,powScale,eta])

end ChaosF.Proofs
