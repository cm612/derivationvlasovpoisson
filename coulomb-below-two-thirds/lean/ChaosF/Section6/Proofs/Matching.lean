module

public import ChaosF.Section6.Proofs.MatchingInputs
public import ChaosF.Section6.Proofs.MatchingScales
public import ChaosF.Section6.Proofs.MatchingBudget
public import ChaosF.Section6.Proofs.StagedSum

@[expose] public section

namespace ChaosF.S6

open MeasureTheory Set
open scoped ENNReal

theorem matching_Jw_nonneg {N : ℕ} (F : Pred) (s : ℝ) (Z : Config N)
    (A : ℝ) (J : Set ℝ) (i j : Fin N) :
    0 ≤ F.Jw s Z A J i j := by
  unfold Pred.Jw
  apply mul_nonneg
  · unfold charge scRho scRf powScale
    positivity
  · apply integral_nonneg
    intro t
    dsimp only
    split_ifs <;> positivity

theorem matching_price_nonneg {N n : ℕ} (F : Pred) (s A : ℝ) (Z : Config N)
    (M : Fin n → Fin N × Fin N) (e d : Fin n) :
    0 ≤ F.price s A Z M e d := by
  have hb (J : Set ℝ) (i k : Fin N) : 0 ≤ F.Bw s Z J i k := by
    unfold Pred.Bw
    apply mul_nonneg
    · unfold charge scTau powScale
      positivity
    · apply integral_nonneg
      intro t
      unfold scRf powScale
      positivity
  dsimp [Pred.price]
  apply mul_nonneg
  · exact mul_nonneg (matching_Jw_nonneg _ _ _ _ _ _ _) (by unfold scRf scRho powScale; positivity)
  · exact add_nonneg (add_nonneg (add_nonneg (hb _ _ _) (hb _ _ _)) (hb _ _ _)) (hb _ _ _)

/-- The sum over a matching is bounded by the coarse sum over the entire list. -/
theorem matching_J_sum {N n : ℕ} (F : Pred) (s A Λ : ℝ) (Z : Config N)
    (S : Finset (Fin N)) (M : Fin n → Fin N × Fin N)
    (hC : F.Coarse s Z A Λ S) (hM : F.MatchOk s A Z S M) :
    (∑ e, F.Jw s Z (A+1) (F.hor N) (M e).1 (M e).2) ≤ Λ * matchJ N := by
  classical
  let emb : Fin n ↪ (Σ _ : Fin N, Fin N) :=
    ⟨fun e => ⟨(M e).1,(M e).2⟩, fun e d h => by
      have h₁ := congrArg Sigma.fst h
      have h₂ : (Sum.inl e : Fin n ⊕ Fin n) = Sum.inl d := hM.matching h₁
      exact Sum.inl.inj h₂⟩
  let J (p : Σ _ : Fin N, Fin N) := F.Jw s Z (A+1) (F.hor N) p.1 p.2
  have hsub : (Finset.univ.map emb) ⊆ S.sigma (fun i => S.erase i) := by
    intro p hp
    obtain ⟨e,_,rfl⟩ := Finset.mem_map.mp hp
    have hne : (M e).2 ≠ (M e).1 := (hM.cand e).1.symm
    exact Finset.mem_sigma.mpr ⟨(hM.mem e).1,Finset.mem_erase.mpr ⟨hne,(hM.mem e).2⟩⟩
  calc
    _ = ∑ e ∈ Finset.univ.map emb, J e := by rw [Finset.sum_map]; rfl
    _ ≤ ∑ e ∈ S.sigma (fun i => S.erase i), J e :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => matching_Jw_nonneg _ _ _ _ _ _ _
    _ ≤ _ := by
      change (∑ e ∈ S.sigma (fun i => S.erase i), F.Jw s Z (A+1) (F.hor N) e.1 e.2) ≤ _
      rw [← Finset.sum_sigma' S (fun i => S.erase i) (fun i j => F.Jw s Z (A+1) (F.hor N) i j)]
      exact hC.sumJ

/-- Apply the finished abstract restoration bound to the matching. All
probabilistic estimates specific to the offsets remain explicit inputs. -/
theorem matching_sum_proof (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ)
    (T pad Cf cf A : ℝ) (hA : 20 ≤ A) (C : ℝ) (m : ℕ) (a : ℝ) (ha : 0 < a)
    (hOffset : MatchingOffsetInput P hP Bs T pad Cf cf)
    (hCap : MatchingCapInput P hP Bs T pad Cf cf A hA)
    (hPrice : MatchingPriceInput P hP Bs T pad Cf cf A hA C m)
    (hMeas : MatchingMeasurableInput P hP Bs T pad Cf cf)
    (hMean : MatchingMeanInput P hP Bs T pad Cf cf A hA C m)
    (hSecond : MatchingSecondInput P hP Bs T pad Cf cf A hA C m)
    (hStep : MatchingStepInput P hP Bs T pad Cf cf A hA C m)
    (hProd : MatchingProductInput P hP Bs T pad Cf cf A hA C m) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (s : ℝ), N₀ ≤ N → F.Setup s P Bs T pad Cf cf N → ∀ (Zh : Config N) (S : Finset (Fin N)), F.Coarse s Zh A (C * logScale N ^ m) S →
      ∀ (n : ℕ) (M : Fin n → Fin N × Fin N), F.MatchOk s A Zh S M → ∀ t₁ t₂, s ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ F.θ → ∀ ξ : Fin N → Pos,
        Measure.pi (F.pairLaw s Zh M) {ω | (N : ℝ) ^ (-c) * (likelihoodScale N * scTau N) < |∑ e, F.Xval s Zh (Icc t₁ t₂) M ξ {e} ω e|} ≤ ENNReal.ofReal (Real.exp (-a * likelihoodScale N)) := by
  classical
  obtain ⟨Co,hCo,No,ho⟩ := hOffset
  obtain ⟨Cv,hCv,Nv,hv⟩ := hCap
  obtain ⟨Cw,hCw,Nw,hw⟩ := hPrice
  obtain ⟨Cm,hCm,Nm,hm⟩ := hMean
  obtain ⟨Cs,hCs,Ns,hs⟩ := hSecond
  obtain ⟨Ct,hCt,Nt,ht⟩ := hStep
  obtain ⟨Cp,hCp,Np,hp⟩ := hProd
  let K := max Ct Cp
  let C₀ := max C 0
  have hK : 0 < K := hCt.trans_le (le_max_left _ _)
  have hC₀ : 0 ≤ C₀ := le_max_right _ _
  obtain ⟨Nsc,hsc⟩ := matching_concrete_scales Cv (Cm*C₀) (Cs*C₀) (K*Cw) hCv.le
    (by positivity) (by positivity) (by positivity) m
  obtain ⟨Ndy,hdy⟩ := matching_stage_tuning a ha
  let N₀ := max (max (max No Nv) (max Nw Nm)) (max (max Ns Nt) (max Np (max Nsc Ndy)))
  refine ⟨(0.00001:ℝ),by norm_num,N₀,?_⟩
  intro F N s hN hF Z S hC n M hM t₁ t₂ h₁ h₂ h₃ ξ
  have hNo : No ≤ N := by dsimp [N₀] at hN; omega
  have hNv : Nv ≤ N := by dsimp [N₀] at hN; omega
  have hNw : Nw ≤ N := by dsimp [N₀] at hN; omega
  have hNm : Nm ≤ N := by dsimp [N₀] at hN; omega
  have hNs : Ns ≤ N := by dsimp [N₀] at hN; omega
  have hNt : Nt ≤ N := by dsimp [N₀] at hN; omega
  have hNp : Np ≤ N := by dsimp [N₀] at hN; omega
  have hNsc : Nsc ≤ N := by dsimp [N₀] at hN; omega
  have hNdy : Ndy ≤ N := by dsimp [N₀] at hN; omega
  have hN0 : 0 < N := by have := hF.two; omega
  have hx : (0:ℝ) < N := by exact_mod_cast hN0
  have hL : 0 ≤ logScale N := by
    apply Real.log_nonneg
    have h' : (2:ℝ) ≤ N := by exact_mod_cast hF.two
    linarith
  let J := Icc t₁ t₂
  let μ := F.pairLaw s Z M
  have : ∀ e, IsProbabilityMeasure (μ e) := by
    intro e
    have hi := (ho F N s hNo hF).2.1
    haveI := hi (Z (M e).1)
    haveI := hi (Z (M e).2)
    dsimp [μ, Pred.pairLaw]
    infer_instance
  let X (Q : Finset (Fin n)) (ω : Fin n → Pos × Pos) (e : Fin n) :=
    if e ∈ Q then F.Xval s Z J M ξ Q ω e else 0
  let b := Cv * sStar2 F.E N
  have hb : 0 < b := by
    unfold b sStar2 Env.ε charge coreRadius
    positivity
  let g (e : Fin n) := F.Jw s Z (A+1) (F.hor N) (M e).1 (M e).2
  let mm (e : Fin n) := Cm*g e*matchMeanLoss N
  let ss (e : Fin n) := Cs*logScale N*(charge N/scRho N)*g e
  let ww (e d : Fin n) := K*logScale N*F.price s A Z M e d
  let W := (K*Cw)*logScale N^(m+1)*matchPriceScale N
  have hX (Q : Finset (Fin n)) (e : Fin n) : Measurable (fun ω => X Q ω e) := by
    by_cases h : e ∈ Q
    · simpa [X,h,J] using (hMeas F N s hF t₁ t₂ h₁ h₂ h₃).2 Z ξ n M Q e
    · simp [X,h]
  have hind (Q : Finset (Fin n)) (e : Fin n) (he : e ∈ Q)
      (ω ω' : Fin n → Pos × Pos) (hd : ∀ d, d = e ∨ d ∉ Q → ω d = ω' d) :
      X Q ω e = X Q ω' e := by
    simpa [X,he,J] using (hv F N s hNv hF Z n M hM.matching t₁ t₂ h₁ h₂ h₃ ξ Q e he).2
      ω ω' (hd e (Or.inl rfl)) (fun d hd' => hd d (Or.inr hd'))
  have hcap (Q : Finset (Fin n)) (ω : Fin n → Pos × Pos) (e : Fin n) : |X Q ω e| ≤ b := by
    by_cases he : e ∈ Q
    · simpa [X,he,J,b] using (hv F N s hNv hF Z n M hM.matching t₁ t₂ h₁ h₂ h₃ ξ Q e he).1 ω
    · simpa [X,he] using hb.le
  have hmean (Q : Finset (Fin n)) (e : Fin n) (he : e ∈ Q) (ω : Fin n → Pos × Pos) :
      |∫ x, X Q (Function.update ω e x) e ∂(μ e)| ≤ mm e := by
    simpa [X,he,μ,J,mm,g,matchMeanLoss] using hm F N s hNm hF Z S hC n M hM t₁ t₂ h₁ h₂ h₃ ξ Q e he ω
  have hsq (e : Fin n) (ω : Fin n → Pos × Pos) :
      ∫ x, X Finset.univ (Function.update ω e x) e ^ 2 ∂(μ e) ≤ ss e := by
    simpa [X,μ,J,ss,g] using hs F N s hNs hF Z S hC n M hM t₁ t₂ h₁ h₂ h₃ ξ e ω
  have hww (e d : Fin n) : 0 ≤ ww e d := by
    dsimp [ww]
    exact mul_nonneg (by positivity) (matching_price_nonneg _ _ _ _ _ _ _)
  have hweight_mono (D : Finset (Fin n)) (e : Fin n) (k : ℝ) (hk : k ≤ K) :
      ∑ d ∈ D, k*logScale N*F.price s A Z M e d ≤ ∑ d ∈ D, ww e d := by
    apply Finset.sum_le_sum
    intro d hd
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk hL)
      (matching_price_nonneg _ _ _ _ _ _ _)
  have hstep (Q Q' : Finset (Fin n)) (hsub : Q ⊆ Q') (e : Fin n) (he : e ∈ Q)
      (ω : Fin n → Pos × Pos) :
      ∫ x, |X Q (Function.update ω e x) e - X Q' (Function.update ω e x) e| ∂(μ e) ≤
        ∑ d ∈ Q'.erase e, ww e d := by
    have hh := (ht F N s hNt hF Z S hC n M hM t₁ t₂ h₁ h₂ h₃ ξ Q Q' hsub e he ω).trans
      (hweight_mono (Q'.erase e) e Ct (le_max_left _ _))
    simpa [X,he,hsub he,μ,J] using hh
  have hprod (κ : Fin n → ℕ) (S₁ : Finset (Fin n)) :
      ∫ ω, ∏ e ∈ S₁, |X {e} ω e - X (Finset.univ.filter fun d => κ d = κ e) ω e| ∂(Measure.pi μ) ≤
        ∏ e ∈ S₁, ∑ d ∈ (Finset.univ.filter fun d => κ d = κ e).erase e, ww e d := by
    have hh := hp F N s hNp hF Z S hC n M hM t₁ t₂ h₁ h₂ h₃ ξ κ S₁
    refine (by simpa [X,μ,J] using hh : _ ≤
      ∏ e ∈ S₁, ∑ d ∈ (Finset.univ.filter fun d => κ d = κ e).erase e, Cp*logScale N*F.price s A Z M e d).trans ?_
    apply Finset.prod_le_prod₀
    · intro e _
      exact Finset.sum_nonneg (fun d _ => mul_nonneg (by positivity) (matching_price_nonneg _ _ _ _ _ _ _))
    · exact fun e _ => hweight_mono _ e Cp (le_max_right _ _)
  have hW : ∑ e, ∑ d ∈ Finset.univ.erase e, ww e d ≤ W := by
    simp only [ww, ← Finset.mul_sum]
    have hh : ∑ e, ∑ d ∈ Finset.univ.erase e, F.price s A Z M e d ≤ Cw*logScale N^m*matchPriceScale N := by
      simpa [matchPriceScale,mul_assoc] using hw F N s hNw hF Z S hC n M hM
    apply (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ K*logScale N)).trans_eq
    dsimp [W]
    rw [pow_succ]
    ring
  have hW0 : 0 ≤ W := (Finset.sum_nonneg fun e _ => Finset.sum_nonneg fun d _ => hww e d).trans hW
  have hg : ∑ e, g e ≤ C₀*logScale N^m*matchJ N := by
    refine (matching_J_sum F s A _ Z S M hC hM).trans ?_
    have hJ0 : 0 ≤ matchJ N := by simp only [matchJ, likelihoodScale, jStar, scTau, scRho, scRf, powScale, charge]; positivity
    dsimp [C₀]
    gcongr
    exact le_max_left _ _
  have hL0 : 0 ≤ matchMeanLoss N := by unfold matchMeanLoss scRho scRf scBf powScale; positivity
  have hs0 : 0 ≤ charge N/scRho N := by unfold charge scRho powScale; positivity
  have hmass : (∑ e, mm e) ≤ (Cm*C₀)*logScale N^m*matchJ N*matchMeanLoss N := by
    have he : (∑ e, mm e) = Cm*(∑ e, g e)*matchMeanLoss N := by
      simp only [mm, Finset.sum_mul, Finset.mul_sum]
    rw [he]
    have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hg hCm.le) hL0
    exact hh.trans_eq (by ring)
  have hss : (∑ e, ss e) ≤ (Cs*C₀)*logScale N^(m+1)*(charge N/scRho N)*matchJ N := by
    simp only [ss, ← Finset.mul_sum]
    have hh := mul_le_mul_of_nonneg_left hg (mul_nonneg (mul_nonneg hCs.le hL) hs0)
    exact hh.trans_eq (by rw [pow_succ]; ring)
  have hm0 : 0 ≤ ∑ e, mm e := Finset.sum_nonneg fun e _ =>
    mul_nonneg (mul_nonneg hCm.le (matching_Jw_nonneg _ _ _ _ _ _ _)) hL0
  have hss0 : 0 ≤ ∑ e, ss e := Finset.sum_nonneg fun e _ =>
    mul_nonneg (by positivity) (matching_Jw_nonneg _ _ _ _ _ _ _)
  obtain ⟨hb',hm',hs',hW'⟩ := hsc N hNsc F.E.β hF.env.beta
  obtain ⟨j,hTwo,ht1,ht',hj,hjlo,hjhi,hprob,hfinal⟩ := hdy N hNdy
  let t := (a+1)*(N:ℝ)^(0.100315:ℝ)
  have hbud := (matching_stage_numeric (N:ℝ) (by exact_mod_cast (show 1 ≤ N by omega)) j (∑ e, mm e) (∑ e, ss e) b W t
    hm0 hss0 hb hW0 (zero_le_one.trans ht1) (hmass.trans hm') (hss.trans hs') hb' hW' ht' hj hjlo hjhi).trans hfinal
  have htail := staged_sum_proof μ X hX hind b hb hcap mm hmean ss hsq ww hww hstep hprod W hW j t ht1
  refine (measure_mono ?_).trans (htail.trans ?_)
  · intro ω hω
    have hgoal : (N:ℝ)^(-0.00001:ℝ) * (likelihoodScale N * scTau N) = (N:ℝ)^(0.000111:ℝ) := by
      rw [match_p_tau N hN0, ← Real.rpow_add hx]
      norm_num
    have hω' : (N:ℝ)^(-0.00001:ℝ) * (likelihoodScale N*scTau N) <
        |∑ e, F.Xval s Z (Icc t₁ t₂) M ξ {e} ω e| := hω
    rw [hgoal] at hω'
    simpa [X,J,Set.mem_ofPred_eq] using hbud.trans_lt hω'
  · apply ENNReal.ofReal_le_ofReal
    rw [show likelihoodScale N = (N:ℝ)^(0.100315:ℝ) by norm_num [likelihoodScale,eta]]
    exact hprob

end ChaosF.S6
