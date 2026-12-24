module

public import ChaosF.Section7.Proofs.MarkerInputs
public import ChaosF.Section7.Proofs.MarkerMeasurable
public import ChaosF.Section7.Proofs.MarkerScales
public import ChaosF.Section7.Proofs.MarkerBudget
public import ChaosF.Section6.Proofs.MatchingInputs
public import ChaosF.Section6.Proofs.FrozenOffsets
public import ChaosF.Section6.Proofs.StagedSum

@[expose] public section

namespace ChaosF.S7

open MeasureTheory Set S6
open scoped ENNReal

private theorem marker_Bw_nonneg {N : ℕ} (F : Pred) (s : ℝ) (Z : Config N)
    (J : Set ℝ) (i k : Fin N) : 0 ≤ F.Bw s Z J i k := by
  unfold Pred.Bw
  apply mul_nonneg
  · unfold charge scTau powScale
    positivity
  · apply integral_nonneg
    intro t
    unfold scRf powScale
    positivity

private theorem marker_bpair_nonneg {N n : ℕ} (F : Pred) (s : ℝ) (Z : Config N)
    (M : Fin n → Fin N × Fin N) (e d : Fin n) : 0 ≤ bpair F s Z M e d := by
  unfold bpair
  exact Finset.sum_nonneg fun k _ => add_nonneg
    (le_min zero_le_one (marker_Bw_nonneg _ _ _ _ _ _))
    (le_min zero_le_one (marker_Bw_nonneg _ _ _ _ _ _))

private theorem marker_case_bounds (P : Prof) (hP : P.Ok) {N : ℕ} {a₀ θ s : ℝ}
    {E₁ E₂ : ℝ → ℝ} {t₁ t₂ a' h' α h₀ : ℝ} (hs : s ≤ θ) (hN : 0 < N)
    (hcase : MarkCase P N a₀ θ s E₁ E₂ t₁ t₂ a' h' α h₀) :
    (s ≤ t₁ ∧ t₁ ≤ t₂ ∧ t₂ ≤ θ) ∧
    (∀ t, 0 ≤ E₁ t ∧ E₁ t ≤ 1) ∧ (∀ t, 0 ≤ E₂ t ∧ E₂ t ≤ 1) ∧
    0 < α ∧ 0 < h₀ := by
  have hout (u t : ℝ) : 0 ≤ outMark P N u t ∧ outMark P N u t ≤ 1 :=
    hP.φm.2.1 _
  have hin (u v t : ℝ) : 0 ≤ inMark u v t ∧ inMark u v t ≤ 1 := by
    unfold inMark
    split_ifs <;> norm_num
  have hz (_t : ℝ) : 0 ≤ (0:ℝ) ∧ (0:ℝ) ≤ 1 := by norm_num
  have hxN : (0:ℝ) < N := by exact_mod_cast hN
  have hH : 0 < scH N := by unfold scH powScale; positivity
  have h₁ : 0 < sch1 N := by unfold sch1 powScale; positivity
  have hM : 0 < hMark N := by unfold hMark sch1 powScale; positivity
  have hτ : 0 < scTau N := by unfold scTau powScale; positivity
  cases hcase with
  | outerSuffix b hsb hbθ _ =>
    exact ⟨⟨hsb,hbθ,le_rfl⟩,hout _,hout _,div_pos h₁ hM,h₁⟩
  | outerStep b hsb hbθ _ =>
    exact ⟨⟨le_rfl,hsb,hbθ⟩,hout _,hz,zero_lt_one,h₁⟩
  | outerStart =>
    exact ⟨⟨le_rfl,hs,le_rfl⟩,hout _,hz,zero_lt_one,hτ⟩
  | innerSuffix a b T Ea _ _ hsb _ hbT hTθ _ hEa =>
    rcases hEa with hEa|hEa <;> rw [hEa]
    · exact ⟨⟨hsb,hbT,hTθ⟩,hin _ _,hin _ _,zero_lt_one,hH⟩
    · exact ⟨⟨hsb,hbT,hTθ⟩,hz,hin _ _,zero_lt_one,hH⟩
  | innerStep a b Ea _ _ hsb hbθ _ hEa =>
    rcases hEa with hEa|hEa <;> rw [hEa]
    · exact ⟨⟨le_rfl,hsb,hbθ⟩,hin _ _,hz,zero_lt_one,hH⟩
    · exact ⟨⟨le_rfl,hsb,hbθ⟩,hz,hz,zero_lt_one,hH⟩

set_option maxHeartbeats 2000000 in
/-- The one-matching marker bound, conditional on the three local estimates
and the offset law and measurability interfaces from Section 6. -/
theorem marker_matching_proof (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ)
    (T pad Cf cf A : ℝ) (hA : 20 ≤ A) (C : ℝ) (m : ℕ) (a : ℝ) (ha : 0 < a)
    (hOffset : MatchingOffsetInput P hP Bs T pad Cf cf)
    (hMeas : MatchingMeasurableInput P hP Bs T pad Cf cf)
    (hMean : MarkerMeanInput P Bs T pad Cf cf hP A hA C m)
    (hSecond : MarkerSecondInput P Bs T pad Cf cf hP A hA C m)
    (hRestore : MarkerRestoreInput P Bs T pad Cf cf hP A hA C m) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (s : ℝ), N₀ ≤ N → F.Setup s P Bs T pad Cf cf N → ∀ (E₁ E₂ : ℝ → ℝ) (t₁ t₂ a' h' α h₀ : ℝ), MarkCase P N F.α F.θ s E₁ E₂ t₁ t₂ a' h' α h₀ →
      ∀ (Zh : Config N) (S : Finset (Fin N)), F.Coarse s Zh A (C * logScale N ^ m) S → ∀ (n : ℕ) (M : Fin n → Fin N × Fin N) (w : Fin n → Fin N), MarkMatch F s A (C * logScale N ^ m) Zh S t₁ t₂ a' h' M w →
        ∀ ξ : Fin N → Pos, Measure.pi (F.pairLaw s Zh M) {ω | (N : ℝ) ^ (-c) * (likelihoodScale N * h₀) < |∑ e, Xmk F s E₁ E₂ Zh (Icc t₁ t₂) M ξ {e} ω e|} ≤ ENNReal.ofReal (Real.exp (-a * likelihoodScale N)) := by
  classical
  obtain ⟨Co,hCo,No,ho⟩ := hOffset
  obtain ⟨Cm,hCm,jm,Nm,hm⟩ := hMean
  obtain ⟨Cv,hCv,jv,Nv,hv⟩ := hSecond
  obtain ⟨Cw,hCw,jw,Nw,hw⟩ := hRestore
  let C₀ := max C 0
  have hC₀ : 0 ≤ C₀ := le_max_right _ _
  obtain ⟨Nsc,hsc⟩ := marker_concrete_scales (Cm*C₀) (Cv*C₀) Cv (Cw*C₀)
    (jm+m) (jv+m) jv (jw+m) (by positivity) (by positivity) hCv.le (by positivity)
  obtain ⟨Ndy,hdy⟩ := marker_stage_tuning a ha
  let N₀ := max (max No Nm) (max (max Nv Nw) (max Nsc Ndy))
  refine ⟨(0.00001:ℝ),by norm_num,N₀,?_⟩
  intro F N s hN hF E₁ E₂ t₁ t₂ a' h' α h₀ hc Z S hC n M w hM ξ
  dsimp [N₀] at hN
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by have := hF.two; omega)
  have hL : 0 < logScale N := Real.log_pos (by linarith)
  obtain ⟨⟨h₁,h₂,h₃⟩,hE₁,hE₂,hα,hh₀⟩ := marker_case_bounds P hP hF.mem.2 (by exact_mod_cast (zero_lt_one.trans_le hN1)) hc
  have hwin : Icc F.α F.θ ⊆ paddedWindow F.E.T pad := by
    have hpad := hF.env.data.pad_pos
    intro t ht
    exact ⟨by linarith [ht.1,hF.ok.start],by linarith [ht.2,hF.ok.stop]⟩
  have hFP : F.P.Ok := hF.prof.symm ▸ hP
  let μ := F.pairLaw s Z M
  have : ∀ e, IsProbabilityMeasure (μ e) := by
    intro e
    have hi := (ho F N s (by omega) hF).2.1
    have hi₁ := hi (Z (M e).1)
    have hi₂ := hi (Z (M e).2)
    dsimp [μ,Pred.pairLaw]
    infer_instance
  let J := Icc t₁ t₂
  let X := Xmk F s E₁ E₂ Z J M ξ
  have hX (Q : Finset (Fin n)) (e : Fin n) : Measurable (fun ω => X Q ω e) := by
    have hm₁ := marker_measurable F hF.env hFP (hwin hF.mem) hwin E₁ hE₁ (M e).1 (M e).2
    have hm₂ := marker_measurable F hF.env hFP (hwin hF.mem) hwin E₂ hE₂ (M e).1 (M e).2
    exact ((hm₁.sub hm₂).comp (measurable_frozen_shift M Z ξ Q e)).mul
      ((hMeas F N s hF t₁ t₂ h₁ h₂ h₃).2 Z ξ n M Q e)
  have hind (Q : Finset (Fin n)) (e : Fin n) (_ : e ∈ Q)
      (ω ω' : Fin n → Pos × Pos) (h : ∀ d, d = e ∨ d ∉ Q → ω d = ω' d) : X Q ω e = X Q ω' e := by
    simp only [X,Xmk,Pred.Xval,freeze_glue_congr M ξ Q e ω ω' h]
  let mm := (Cm*logScale N^jm)*(jStar N*markerLoss N h')
  let ss := (Cv*logScale N^jv)*(α^2*(charge N^2/scRf N^2))
  let b := (Cv*logScale N^jv)*(α*sStar2 F.E N)
  let wg (e d : Fin n) := (Cw*logScale N^jw)*(jStar N*(scRf N/scRho N)*bpair F s Z M e d)
  let W := (Cw*C₀*logScale N^(jw+m))*(markerOther N h'*(jStar N*(scRf N/scRho N)))
  let B := likelihoodScale N*h₀
  have hb : 0 < b := by unfold b sStar2 Env.ε charge coreRadius; positivity
  have hB : 0 < B := by unfold B likelihoodScale; positivity
  have hMean' (Q : Finset (Fin n)) (e : Fin n) (he : e ∈ Q) (ω : Fin n → Pos × Pos) :
      |∫ x, X Q (Function.update ω e x) e ∂(μ e)| ≤ mm :=
    hm F N s (by omega) hF E₁ E₂ t₁ t₂ a' h' α h₀ hc Z S hC n M w hM ξ Q e he ω
  have hsecond := hv F N s (by omega) hF E₁ E₂ t₁ t₂ a' h' α h₀ hc Z S hC n M w hM ξ
  have hSec' (e : Fin n) (ω : Fin n → Pos × Pos) :
      ∫ x, X Finset.univ (Function.update ω e x) e ^ 2 ∂(μ e) ≤ ss :=
    (hsecond e ω).1
  have hCap' (Q : Finset (Fin n)) (ω : Fin n → Pos × Pos) (e : Fin n) : |X Q ω e| ≤ b :=
    (hsecond e ω).2 Q
  have hrest := hw F N s (by omega) hF E₁ E₂ t₁ t₂ a' h' α h₀ hc Z S hC n M w hM ξ
  have hjR : 0 ≤ jStar N*(scRf N/scRho N) := by
    unfold jStar charge scRho scRf powScale
    positivity
  have hwg (e d : Fin n) : 0 ≤ wg e d := by
    exact mul_nonneg (by positivity) (mul_nonneg hjR (marker_bpair_nonneg _ _ _ _ _ _))
  have hcnt0 : 0 ≤ markerCount N a' h' := by
    cases hc <;> simp only [markerCount,ff,scTau,scRf,scH,sch1,hMark,likelihoodScale,powScale] <;> positivity
  have hoth0 : 0 ≤ markerOther N h' := by
    cases hc <;> simp only [markerOther,ff,scTau,scRf,scH,sch1,hMark,likelihoodScale,powScale] <;> positivity
  have hcnt : (n:ℝ) ≤ C₀*logScale N^m*markerCount N a' h' := by
    refine hM.count.trans ?_
    change C*logScale N^m*markerCount N a' h' ≤ _
    gcongr
    exact le_max_left _ _
  have hoth : ∑ e, ∑ d ∈ Finset.univ.erase e, bpair F s Z M e d ≤
      C₀*logScale N^m*markerOther N h' := by
    refine hM.other.trans ?_
    change C*logScale N^m*markerOther N h' ≤ _
    gcongr
    exact le_max_left _ _
  have hW : ∑ e, ∑ d ∈ Finset.univ.erase e, wg e d ≤ W := by
    have hf : ∑ e, ∑ d ∈ Finset.univ.erase e, wg e d =
        ((Cw*logScale N^jw)*(jStar N*(scRf N/scRho N))) *
          ∑ e, ∑ d ∈ Finset.univ.erase e, bpair F s Z M e d := by
      simp only [wg, mul_assoc, Finset.mul_sum]
    rw [hf]
    refine (mul_le_mul_of_nonneg_left hoth (by positivity)).trans_eq ?_
    unfold W
    rw [pow_add]
    ring
  have hmm0 : 0 ≤ mm := by
    simp only [mm,jStar,markerLoss,gz,charge,scRho,scRf,scBf,powScale]
    positivity
  have hss0 : 0 ≤ ss := by simp only [ss,charge,scRf,powScale]; positivity
  have hm' : ∑ _ : Fin n, mm ≤ (Cm*C₀*logScale N^(jm+m)) *
      (markerCount N a' h' * (jStar N*markerLoss N h')) := by
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right hcnt hmm0).trans_eq ?_
    unfold mm
    rw [pow_add]
    ring
  have hv' : ∑ _ : Fin n, ss ≤ (Cv*C₀*logScale N^(jv+m)) *
      (markerCount N a' h' * (α^2*(charge N^2/scRf N^2))) := by
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right hcnt hss0).trans_eq ?_
    unfold ss
    rw [pow_add]
    ring
  obtain ⟨hma,hva,hba,hwa⟩ := hsc N (by omega) P F.α F.θ s E₁ E₂ t₁ t₂ a' h' α h₀ F.E.β hc hF.env.beta
  obtain ⟨D,ht,ht',hD,hdlo,hdhi,hprob,hfin⟩ := hdy N (by omega)
  let t := (a+1)*(N:ℝ)^(0.100315:ℝ)
  have hBound := marker_stage_scaled N hN1 D B (∑ _ : Fin n, mm) (∑ _ : Fin n, ss) b W t hB
    (Finset.sum_nonneg fun _ _ => hmm0) (Finset.sum_nonneg fun _ _ => hss0) hb
    ((Finset.sum_nonneg fun e _ => Finset.sum_nonneg fun d _ => hwg e d).trans hW) (zero_le_one.trans ht)
    ((div_le_div_of_nonneg_right hm' hB.le).trans hma)
    ((div_le_div_of_nonneg_right hv' (by positivity)).trans hva) hba
    hwa ht' hD hdlo hdhi
  have htail := staged_sum_proof μ X hX hind b hb hCap' (fun _ => mm) hMean'
    (fun _ => ss) hSec' wg hwg hrest.1 hrest.2 W hW D t ht
  refine (measure_mono ?_).trans (htail.trans ?_)
  · intro ω hω
    change (N:ℝ)^(-0.00001:ℝ)*B < |∑ e, X {e} ω e| at hω
    rw [mul_comm ((N:ℝ)^(-0.00001:ℝ)) B] at hω
    exact hBound.trans_lt ((mul_le_mul_of_nonneg_left hfin hB.le).trans_lt hω)
  · apply ENNReal.ofReal_le_ofReal
    rw [show likelihoodScale N = (N:ℝ)^(0.100315:ℝ) by norm_num [likelihoodScale,eta]]
    exact hprob

end ChaosF.S7
