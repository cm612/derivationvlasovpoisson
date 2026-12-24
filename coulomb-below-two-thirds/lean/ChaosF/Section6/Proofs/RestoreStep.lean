module
public import ChaosF.Section6.Proofs.RestoreReferenceFine
public import ChaosF.Section6.Proofs.RestoreOneDensity
public import ChaosF.Section6.Proofs.RestoreOneExpectation
public import ChaosF.Section6.Proofs.RestoreLogScale
public import ChaosF.Section6.Proofs.RestorePriceAssembly
public import ChaosF.Section6.Proofs.RestoreGuarded
public import ChaosF.Section6.Proofs.PriceSelected
public import ChaosF.Section6.Proofs.FrozenWeight
public import RepulsiveChaos.Step.Rest.Scales

@[expose] public section
namespace ChaosF.S6
open Set MeasureTheory ChaosF.Proofs
open scoped ENNReal

set_option maxHeartbeats 800000 in
theorem restore_step_proof (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf A : ℝ) (hA : 20 ≤ A) (C : ℝ) (m : ℕ) :
    ∃ C' : ℝ, 0 < C' ∧ ∃ N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (s : ℝ), N₀ ≤ N → F.Setup s P Bs T pad Cf cf N → ∀ (Zh : Config N) (S : Finset (Fin N)), F.Coarse s Zh A (C * logScale N ^ m) S →
      ∀ (n : ℕ) (M : Fin n → Fin N × Fin N), F.MatchOk s A Zh S M → ∀ t₁ t₂, s ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ F.θ → ∀ (ξ : Fin N → Pos) (C₁ C₂ : Finset (Fin n)), C₁ ⊆ C₂ → ∀ e ∈ C₁, ∀ ω : Fin n → Pos × Pos,
        ∫ x, |F.Xval s Zh (Icc t₁ t₂) M ξ C₁ (Function.update ω e x) e - F.Xval s Zh (Icc t₁ t₂) M ξ C₂ (Function.update ω e x) e| ∂(F.pairLaw s Zh M e) ≤
          ∑ d ∈ C₂.erase e, C' * logScale N * F.price s A Zh M e d := by
  classical
  by_cases hcf : 0 < Cf
  swap
  · exact ⟨1,one_pos,1,fun F N s _ h => (hcf h.env.data.C_pos).elim⟩
  by_cases hpad : 0 < pad
  swap
  · exact ⟨1,one_pos,1,fun F N s _ h => (hpad h.env.data.pad_pos).elim⟩
  obtain ⟨N₁,h₁⟩ := cap_scales Cf
  obtain ⟨N₂,h₂⟩ := nc_small_scales Cf
  obtain ⟨N₃,h₃⟩ := cap_small_power (100194*eta) (pad/2) (by norm_num [eta]) (half_pos hpad)
  obtain ⟨_,_,N₄,h₄⟩ := offset_density_proof P hP Bs T pad Cf cf
  obtain ⟨N₅,h₅⟩ := probe_scales Cf 1 one_pos Bs
  obtain ⟨K,hK,N₆,h₆⟩ := restore_one_density P hP Bs T pad Cf cf
  obtain ⟨N₇,h₇⟩ := restore_guarded_integrands P hP Bs T pad Cf cf A hA C m
  obtain ⟨U,V,hU,hV,hUV⟩ := restore_uniform_fine_weight Bs
  let D := 3000*max 0 (Bs 1)+728
  let L := (Real.log 2)⁻¹+2
  let J := 16*Real.pi*(2+max 0 (Bs 0)) + 8*U*(256*Real.pi*L+16*Real.pi)+V
  have hD : 0 < D := by unfold D; positivity
  have hJ : 0 < J := by unfold J L; positivity
  refine ⟨7168*Cf*K*(J*D),by positivity,
    max (max N₁ N₂) (max (max N₃ N₄) (max N₅ (max N₆ N₇))),?_⟩
  intro F N s hN hF Zh S hS n M hM a b ha hab hb ξ Q Q' hQQ e _ ω
  obtain ⟨he,hρ,hR,hτ,hb₀,heρ,hrho,hs,hspace⟩ := h₁ N (by omega) F.E.β hF.env.beta
  obtain ⟨hexp,hsmall⟩ := h₂ N (by omega)
  have hτpad : scTau N ≤ pad/2 := by
    unfold scTau powScale
    push_cast
    simpa only [neg_mul] using h₃ N (by omega)
  have hPF : F.P.Ok := hF.prof.symm ▸ hP
  let i := (M e).1
  let j := (M e).2
  let R := scRf N
  let ρ := scRho N
  let w := ‖(F.rel s Zh i j F.α).2‖
  let BW := ∑ d ∈ Q'.erase e, restorePairRow (F:=F) s Zh M e d
  let δ := D*R*BW
  let μ := F.pairLaw s Zh M e
  let W := F.Jw s Zh (A+1) (F.hor N) i j
  have hfast : scBf N/2 ≤ w := (hM.cand e).2.1
  have hw : 0 < w := (half_pos hb₀).trans_le hfast
  have hBW : 0 ≤ BW := by
    unfold BW
    apply Finset.sum_nonneg
    intro d _
    unfold restorePairRow
    exact add_nonneg (add_nonneg (add_nonneg (matching_Bw_nonneg ..) (matching_Bw_nonneg ..))
      (matching_Bw_nonneg ..)) (matching_Bw_nonneg ..)
  have hδ : 0 ≤ δ := by unfold δ; positivity
  have hprob := (h₄ F N s (by omega) hF).2.1
  haveI : IsProbabilityMeasure (F.offLaw N s (Zh i)) := hprob _
  haveI : IsProbabilityMeasure (F.offLaw N s (Zh j)) := hprob _
  letI : IsProbabilityMeasure μ := by unfold μ Pred.pairLaw; infer_instance
  obtain ⟨G,hGm,hG₀,hGp,hGi⟩ := hUV F.E F.Kt N hF.env.cut he heρ hF.ok.smoothed δ hδ
  have hlog := restore_log_scale N hF.two F.E.β hF.env.beta
  have hlog₁ : 1 ≤ logScale N := RepulsiveChaos.StepRest.step_logScale_one_le hF.two
  have hL₁ : 0 ≤ logScale N := zero_le_one.trans hlog₁
  have hmass : (∫⁻ x, ENNReal.ofReal (G x)) ≤ ENNReal.ofReal (J*logScale N*δ) := by
    refine hGi.trans (ENNReal.ofReal_le_ofReal ?_)
    unfold J
    have hlog' : Real.logb 2 ((2*scRho N)/(F.E.ε N))+2 ≤ L*logScale N := hlog
    have hA₀ : 0 ≤ 16*Real.pi*(2+max 0 (Bs 0)) := by positivity
    have hB₀ : 0 ≤ 8*U := by positivity
    have hδ₁ : δ ≤ logScale N*δ := by simpa using mul_le_mul_of_nonneg_right hlog₁ hδ
    have hh := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hlog' (show 0 ≤ 256*Real.pi by positivity)) hB₀) hδ
    nlinarith only [hh,mul_le_mul_of_nonneg_left hδ₁ hA₀,
      mul_le_mul_of_nonneg_left hδ₁ (show 0 ≤ 8*U*(16*Real.pi) by positivity),
      mul_le_mul_of_nonneg_left hδ₁ hV.le]
  let E := K*(2/R)^3*(J*logScale N*δ)
  have hE : 0 ≤ E := by unfold E; positivity
  have hcond (Q₀ : Finset (Fin n)) (t : ℝ) (ht : t ∈ Icc s F.θ) :
      (∫⁻ x, ENNReal.ofReal (G ((F.dz s (frozenArray Zh M ξ Q₀ ω e x) i j t).1)) ∂μ) ≤
        ENNReal.ofReal E := by
    refine (h₆ F N s (by omega) hF Zh n M hM.matching e (inferInstance : IsProbabilityMeasure μ) ξ Q₀ ω t ht
      (fun z => ENNReal.ofReal (G z)) hGm.ennreal_ofReal).trans ?_
    refine (mul_le_mul_of_nonneg_left hmass (by positivity)).trans_eq ?_
    unfold E
    rw [ENNReal.ofReal_mul (show 0 ≤ K*(2/R)^3 by positivity)]
  have hguard (x : Pos × Pos) :=
    h₇ (by omega : N₇ ≤ N) hF Zh S hS M hM (Icc a b) ξ Q Q' hQQ e (Function.update ω e x)
  have hwork := restore_one_expectation s Zh M hM.matching ξ Q Q' hQQ ω e
    P Bs T pad Cf cf hF hPF a b ha hb hexp hsmall hs hspace hrho he heρ hb₀ hfast hR hτ
    G hGm hG₀ (ENNReal.ofReal E) hGp
    (fun x => ⟨(hguard x).1.1,(hguard x).1.2,(hguard x).2.1⟩)
    (fun Q₀ _ t ht => hcond Q₀ t ht)
  have hvisit := probe_time_bound s Zh P Bs T pad Cf cf hF i j (h₅ N (by omega) hF.two).2.2.2 hfast
  let X (x : Pos × Pos) := |F.Xval s Zh (Icc a b) M ξ Q (Function.update ω e x) e -
      F.Xval s Zh (Icc a b) M ξ Q' (Function.update ω e x) e|
  have hupdate : Measurable (Function.update ω e) := measurable_update ω
  have hm := (xval_measurable_proof P hP Bs T pad Cf cf F N s hF a b ha hab hb).2 Zh ξ n M
  have hX : Measurable X := (((hm Q e).comp hupdate).sub ((hm Q' e).comp hupdate)).abs
  have hq : 0 ≤ charge N := by unfold charge; positivity
  have hmin : 0 ≤ min 1 w := le_min zero_le_one hw.le
  have hm₀ : 0 ≤ charge N*(4*Cf*min 1 w) := by positivity
  have ht₀ : 0 ≤ 56*R/w := by positivity
  have hB₀ : 0 ≤ charge N*(4*Cf*min 1 w)*(2*E)*(56*R/w) := by positivity
  have hBX : (∫ x, X x ∂μ) ≤ charge N*(4*Cf*min 1 w)*(2*E)*(56*R/w) := by
    apply restore_integral_of_lintegral_le μ X hX (fun _ => abs_nonneg _) _ hB₀
    refine hwork.trans ((mul_le_mul_of_nonneg_left hvisit (by positivity)).trans_eq ?_)
    rw [ENNReal.ofReal_mul (mul_nonneg hm₀ (by positivity)), ENNReal.ofReal_mul hm₀,
      ENNReal.ofReal_mul (show 0 ≤ (2:ℝ) by norm_num)]
    norm_num [w,R,i,j]
  have hW := candidate_weight_ratio s Zh P Bs T pad Cf cf A hF hτpad hs i j (hM.cand e)
  have hW' : (charge N*ρ/R^2)*(min 1 w/w) ≤ 2*W := hW
  have hL₀ : 0 ≤ J*logScale N := mul_nonneg hJ.le hL₁
  have hp := restore_price_algebra (charge N) Cf K (J*logScale N) D R ρ w W BW
    hcf.le hK.le hL₀ hD.le hBW hR hρ hw hW'
  refine hBX.trans ((le_of_eq ?_).trans (hp.trans_eq ?_))
  · unfold E δ
    ring
  · unfold BW
    rw [Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d _
    change _ = (7168*Cf*K*(J*D))*logScale N*(W*(R/ρ)*restorePairRow (F:=F) s Zh M e d)
    ring

end ChaosF.S6
