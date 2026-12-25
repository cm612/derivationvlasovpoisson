module

public import ChaosF.Section3.Proofs.WsK3a

/-! # Part F, `sel:signed`: the transition term of an abstract kernel (prefix `ws_`)

Copy of `TransitionPair.lean` and `Transition.lean` of the growing corollary of Part D with `K = ψ⟨n,M n⟩`. -/

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

namespace ChaosF.Proofs

open ChaosF RepulsiveChaos StressChord StressRest MeasureTheory Set Filter Topology Classical
open scoped ENNReal

variable [ProfileFamily] {n : ℕ} {p : StressParams} {a : StressPaths n} {Cs : ℝ} {M M' : Fin n → ℝ → ws_Op}
  {Q : Fin n → ℝ → ℝ}

set_option maxHeartbeats 700000 in
/-- Adapted from `growing_transition_pair`. Pair version of G9, with the member interval transferred to the whole
physical level budget. Deep fast and retained excursions are disjoint. -/
theorem ws_transition_pair (ha : StressData p a) (hK : ws_Ker p a Cs M M' Q)
    {Cψ Cθ : ℝ} (hCψ : ∀ w : Pos, ‖fderiv ℝ stressPsi w‖ ≤ Cψ)
    (hθ : ∀ r, 0 ≤ deriv stressTheta r ∧ deriv stressTheta r ≤ Cθ)
    {i j : Fin n} (hij : i ≠ j) {m : ℝ → Finset (Fin n)} (hm : GrowingList p m) :
    ENNReal.ofReal |∫ t in Icc 0 p.T,(growingPairSet m p.T i j).indicator
      (fun t => deriv stressTheta (relR a t i j)*inner ℝ (relN a t i j) (relV a t i j)*ws_K a M i j t) t| ≤
      ENNReal.ofReal (2*Cθ*Cs)+ENNReal.ofReal Cθ*
        (ENNReal.ofReal (∫ t in Icc 0 p.T,ws_D p a Cs Cψ Q (growingPairSet m p.T i j) i j t)+
          ENNReal.ofReal (2*Cs)*(∫⁻ ρ in Icc (1/2:ℝ) 1,fastLevel a 1 p.T ρ i j)+
          ENNReal.ofReal (4*Cs)*(∫⁻ ρ in Icc (1/2:ℝ) 1,
            pairLevel a growingProj 1 p.T ρ growingEmptyFrames i j)) := by
  have hT := ha.valid.2.2.1
  have hTmem : p.T ∈ Icc 0 p.T := ⟨hT,le_rfl⟩
  have hCs : 0 ≤ Cs := hK.nonneg
  have hCψ0 : 0 ≤ Cψ := le_trans (norm_nonneg _) (hCψ 0)
  let S := growingPairSet m p.T i j
  let K := fun t => ws_K a M i j t
  let D := ws_D p a Cs Cψ Q S i j
  let MD := ∫ t in Icc 0 p.T,D t
  let μ := volume.restrict (Icc (1/2:ℝ) 1)
  let V := fun ρ => ENNReal.ofReal (2*Cs)*fastLevel a 1 p.T ρ i j +
    ENNReal.ofReal (4*Cs)*pairLevel a growingProj 1 p.T ρ growingEmptyFrames i j
  have hSm : MeasurableSet S := growingPairSet_measurable hm i j
  have hD : IntegrableOn D (Icc 0 p.T) := ws_D_integrable ha hK hSm hij
  have hD0 : ∀ t, 0 ≤ D t := ws_D_nonneg ha hK hCψ0 S i j
  have hM : 0 ≤ MD := integral_nonneg hD0
  have hH := pressure_speed_one p ha.valid
  have hFm := fastLevel_aemeasurable p a ha hH hTmem i j hij
  have hRm := pairBudget_aemeasurable p a ha hH hTmem growingProj growingEmptyFrames growingEmptyFrames_valid i j hij
  have hVm : AEMeasurable V μ := (aemeasurable_const.mul hFm).add (aemeasurable_const.mul hRm)
  by_cases hne : S.Nonempty
  · obtain ⟨hl,hsub,hcov⟩ := growingPairSet_structure hm i j hne
    let l := sInf S
    have hl' : l ∈ Icc 0 p.T := hl
    obtain ⟨r,hr,heq,hd,_⟩ := scaledR_c1_extension p a ha hH hTmem hij
    have he (t : ℝ) (ht : t ∈ Icc 0 p.T) : r t = relR a t i j := by
      simpa [scaledR] using heq t (by simpa using ht)
    have hdr (t : ℝ) (ht : t ∈ Icc 0 p.T) :
        deriv r t = inner ℝ (relN a t i j) (relV a t i j) := by
      simpa [scaledN,scaledW,scaledV,relV] using hd t (by simpa using ht)
    let W (ρ : ℝ) (e : ℝ × ℝ) : ℝ≥0∞ :=
      ENNReal.ofReal (2*Cs)*(if DeepExcursion (fun t => scaledR a 1 t i j) (1*p.T) ρ e ∧
        (1 < ‖scaledW a 1 e.1 i j‖ ∨ 1 < ‖scaledW a 1 e.2 i j‖) then 1 else 0) +
      ENNReal.ofReal (4*Cs)*(if retainedExcursion a 1 p.T ρ i j e then
        ENNReal.ofReal (excursionDirection a 1 i j e+excursionAffine a growingProj 1 growingEmptyFrames i j e) else 0)
    have hW (ρ : ℝ) : (∑' e, W ρ e) = V ρ := by
      unfold W V fastLevel pairLevel
      rw [ENNReal.tsum_add,ENNReal.tsum_mul_left,ENNReal.tsum_mul_left]
    have hinc (ρ : ℝ) (hρ : ρ ∈ Icc (1/2:ℝ) 1) (e : ℝ × ℝ)
        (hc : CompleteExcursion r p.T ρ e) (hle : l ≤ e.1) :
        ENNReal.ofReal |K e.2-K e.1| ≤ ENNReal.ofReal (∫ t in Ioo e.1 e.2,D t)+W ρ e := by
      have hc' := (complete_congr_interval he e).1 hc
      have h1 : e.1 ∈ Icc 0 p.T := ⟨hc.1,hc.2.1.le.trans hc.2.2.1⟩
      have h2 : e.2 ∈ Icc 0 p.T := ⟨hc.1.trans hc.2.1.le,hc.2.2.1⟩
      have hIS : Ioo e.1 e.2 ⊆ S := fun t ht =>
        (hcov ⟨hle.trans ht.1.le, ht.2.le.trans hc.2.2.1⟩).resolve_right (fun h => by
          have h' : t = l := h
          linarith [ht.1])
      by_cases hdeep : DeepExcursion (fun t => relR a t i j) p.T ρ e
      · have hd' : DeepExcursion (fun t => scaledR a 1 t i j) (1*p.T) ρ e := by
          simpa [scaledR] using hdeep
        by_cases hf : 1 < ‖scaledW a 1 e.1 i j‖ ∨ 1 < ‖scaledW a 1 e.2 i j‖
        · have hcap : |K e.2-K e.1| ≤ 2*Cs := by
            have hh := abs_sub_le (K e.2) 0 (K e.1)
            simp only [sub_zero,zero_sub,abs_neg] at hh
            exact hh.trans (by linarith [ws_K_abs_le hK i j h1, ws_K_abs_le hK i j h2])
          have hW' : ENNReal.ofReal (2*Cs) ≤ W ρ e := by
            unfold W
            simp only [hd',hf,and_self,if_true,mul_one]
            exact le_add_right le_rfl
          exact (ENNReal.ofReal_le_ofReal hcap).trans (hW'.trans (le_add_left le_rfl))
        · have hret : retainedExcursion a 1 p.T ρ i j e := by
            exact ⟨hd',le_of_not_gt (fun h => hf (Or.inl h)),le_of_not_gt (fun h => hf (Or.inr h))⟩
          have hb := ws_deep_variation ha hK hCψ hij hρ.2 hc' hIS
          have hdir0 : 0 ≤ excursionDirection a 1 i j e := Real.sqrt_nonneg _
          have hDint : 0 ≤ ∫ t in Ioo e.1 e.2,D t := integral_nonneg hD0
          refine (ENNReal.ofReal_le_ofReal hb).trans ?_
          rw [ENNReal.ofReal_add hDint (mul_nonneg (by positivity) hdir0),
            ENNReal.ofReal_mul (by positivity : 0 ≤ 4*Cs)]
          apply add_le_add le_rfl
          unfold W
          simp only [hret,if_true,growingEmpty_affine_zero,add_zero]
          exact le_add_left le_rfl
      · exact (ENNReal.ofReal_le_ofReal (ws_shallow_variation ha hK hCψ hij hρ hc' hdeep hIS)).trans
          (le_add_right le_rfl)
    have hlevel := suffix_level_abs_bound (l:=l) (I:=K) hT hr hD hD0 W hinc
    have hlevel' : ∀ᵐ ρ ∂μ,
        ENNReal.ofReal |∑' e : ℝ × ℝ, if CompleteExcursion r p.T ρ e ∧ l ≤ e.1 then K e.2-K e.1 else 0| ≤
          ENNReal.ofReal MD+V ρ := hlevel.mono (fun ρ hh => by rw [hW] at hh; exact hh)
    have hb := suffix_integral_le hl' hr (ws_K_contOn ha hK hij)
      (fun t ht => ws_K_abs_le hK i j ht) hθ hM V hVm hlevel'
    have hEq : (∫ t in Icc l p.T, deriv stressTheta (r t)*deriv r t*K t) =
        ∫ t in Icc l p.T,deriv stressTheta (relR a t i j)*inner ℝ (relN a t i j) (relV a t i j)*K t := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro t ht
      have ht' : t ∈ Icc 0 p.T := ⟨hl'.1.trans ht.1,ht.2⟩
      change deriv stressTheta (r t)*deriv r t*K t = _
      rw [he t ht',hdr t ht']
    change ENNReal.ofReal |∫ t in Icc l p.T,deriv stressTheta (r t)*deriv r t*K t| ≤ _ at hb
    rw [hEq] at hb
    unfold V at hb
    have hfmeas : AEMeasurable (fun ρ => ENNReal.ofReal (2*Cs)*fastLevel a 1 p.T ρ i j) μ := aemeasurable_const.mul hFm
    rw [lintegral_add_left' hfmeas,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,← add_assoc] at hb
    rw [indicator_setIntegral_eq (growingPairSet_measurable hm i j)
      (fun _ ht => ht.1) hsub hcov]
    exact hb
  · have hS : S = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    change ENNReal.ofReal |∫ t in Icc 0 p.T,S.indicator _ t| ≤ _
    rw [hS,Set.indicator_empty]
    simp

set_option maxHeartbeats 700000 in
/-- Adapted from `growing_transition_budget`: the transition budget of the abstract `K`. -/
theorem ws_transition_budget (sigma B : ℝ) (hsigma : 0 < sigma) (hsigma' : sigma < 1) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} (p : StressParams) (a : StressPaths n), p.sigma = sigma → p.extBound = B →
      StressData p a → ∀ (m : ℝ → Finset (Fin n)), GrowingList p m →
      ∀ (Cs : ℝ) (M M' : Fin n → ℝ → ws_Op) (Q : Fin n → ℝ → ℝ), ws_Ker p a Cs M M' Q →
      |(corrC0 p) * p.lam * (∑ i, ∑ j ∈ Finset.Ioi i, ∫ t in Icc 0 p.T, (growingPairSet m p.T i j).indicator
          (fun t => deriv stressTheta (relR a t i j) * inner ℝ (relN a t i j) (relV a t i j) * ws_K a M i j t) t)| ≤
      C * Cs * ws_X p a + C * ws_Qint p a m Q := by
  obtain ⟨Cθ,hCθ,hθsmooth,hθ,_,_⟩ := theta_facts
  obtain ⟨_,_,_,_,_,Cψ,hCψ0,hCψ⟩ := stressPsi_facts
  obtain ⟨CD,hCD,hDbd⟩ := growingTransitionDensity_budget hCψ0
  obtain ⟨CF,hCF,hFbd⟩ := fast_endpoint_excursions
  obtain ⟨CE,hCE,hEfin⟩ := excursionBudget_lt_top
  have hCg1 : (1:ℝ) ≤ ProfileFamily.Cg := ProfileFamily.one_le
  have hCg : (0:ℝ) < ProfileFamily.Cg := zero_lt_one.trans_le hCg1
  refine ⟨ProfileFamily.Cg*(2*Cθ*(2+CD+2*CF+4)),by positivity,?_⟩
  intro n p a _ _ ha m hm Cs M M' Q hK0
  have hT := ha.valid.2.2.1
  have hTmem : p.T ∈ Icc 0 p.T := ⟨hT,le_rfl⟩
  have hlam : 0 < p.lam := ha.valid.2.2.2.2.2.2.2.1
  have hCs : 0 ≤ Cs := hK0.nonneg
  have hH := pressure_speed_one p ha.valid
  obtain ⟨hW,hTr,hB',hE'⟩ := (budgets_continuous_nonneg p a ha).2.2.2.1 p.T hTmem
  let E := (excursionBudget p a p.T).toReal
  let L := p.lam*(p.k:ℝ)^2
  let U := budgetT p a p.T+budgetW p a p.T
  let V := p.lam*(budgetB p a p.T+p.k*budgetE a p.T)
  have hL : 0 ≤ L := by unfold L; positivity
  have hU : 0 ≤ U := add_nonneg hTr hW
  have hV : 0 ≤ V := by unfold V; positivity
  have hE0 : 0 ≤ E := ENNReal.toReal_nonneg
  let μ := volume.restrict (Icc (1/2:ℝ) 1)
  let F := fun (i j : Fin n) ρ => fastLevel a 1 p.T ρ i j
  let R := fun (i j : Fin n) ρ => pairLevel a growingProj 1 p.T ρ growingEmptyFrames i j
  let D := fun i j : Fin n => ∫ t in Icc 0 p.T,ws_D p a Cs Cψ Q (growingPairSet m p.T i j) i j t
  let K := fun (i j : Fin n) t => deriv stressTheta (relR a t i j) *
    inner ℝ (relN a t i j) (relV a t i j)*ws_K a M i j t
  let Z := fun i j => ∫ t in Icc 0 p.T,(growingPairSet m p.T i j).indicator (K i j) t
  have hD0 (i j : Fin n) : 0 ≤ D i j :=
    integral_nonneg (ws_D_nonneg ha hK0 hCψ0 _ i j)
  have hFm (i j : Fin n) (hj : j ∈ Finset.Ioi i) : AEMeasurable (F i j) μ :=
    fastLevel_aemeasurable p a ha hH hTmem i j (Finset.mem_Ioi.mp hj).ne
  have hRm (i j : Fin n) (hj : j ∈ Finset.Ioi i) : AEMeasurable (R i j) μ :=
    pairBudget_aemeasurable p a ha hH hTmem growingProj growingEmptyFrames growingEmptyFrames_valid i j (Finset.mem_Ioi.mp hj).ne
  have hsumint (X : Fin n → Fin n → ℝ → ℝ≥0∞)
      (hX : ∀ i j, j ∈ Finset.Ioi i → AEMeasurable (X i j) μ) :
      (∑ i,∑ j ∈ Finset.Ioi i,∫⁻ ρ,X i j ρ ∂μ) =
        ∫⁻ ρ,∑ i,∑ j ∈ Finset.Ioi i,X i j ρ ∂μ := by
    have hrow (i : Fin n) : AEMeasurable (fun ρ => ∑ j ∈ Finset.Ioi i,X i j ρ) μ := by
      have hh := Finset.aemeasurable_sum (Finset.Ioi i) (f:=fun j ρ => X i j ρ) (hX i)
      convert hh using 1
      funext ρ
      rw [Finset.sum_apply]
    rw [lintegral_finsetSum' _ (fun i _ => hrow i)]
    exact Finset.sum_congr rfl (fun i _ => (lintegral_finsetSum' _ (hX i)).symm)
  have hFsum : ENNReal.ofReal p.lam*(∑ i,∑ j ∈ Finset.Ioi i,∫⁻ ρ,F i j ρ ∂μ) ≤
      ENNReal.ofReal (CF*budgetW p a p.T) := by
    rw [hsumint F hFm]
    simpa [F,μ,fastLevel,ell] using hFbd p a ha hH hTmem
  have hRsum : ENNReal.ofReal p.lam*(∑ i,∑ j ∈ Finset.Ioi i,∫⁻ ρ,R i j ρ ∂μ) ≤
      ENNReal.ofReal E := by
    rw [hsumint R hRm,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hEq (ρ : ℝ) : ENNReal.ofReal p.lam*∑ i,∑ j ∈ Finset.Ioi i,R i j ρ =
        levelBudget p a growingProj 1 p.T ρ growingEmptyFrames (fun _ _ _ => True) := by
      simp [R,levelBudget,pairLevel,ell]
    simp only [hEq]
    have hfin : excursionBudget p a p.T ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hEfin p a ha p.T hTmem)
    unfold E
    rw [ENNReal.ofReal_toReal hfin]
    apply le_sSup
    exact ⟨1,Or.inl rfl,growingProj,1,growingEmptyFrames,hH,growingEmptyFrames_valid,rfl⟩
  set QI := ws_Qint p a m Q with hQI
  have hQI0 : 0 ≤ QI := by
    rw [hQI]; exact ws_Qint_nonneg ha hK0 m
  have hDsum : ENNReal.ofReal p.lam * (∑ i,∑ j ∈ Finset.Ioi i,ENNReal.ofReal (D i j)) ≤
      ENNReal.ofReal (CD*Cs*(L+U+V)+QI) := by
    have hrow (i : Fin n) : (∑ j ∈ Finset.Ioi i,ENNReal.ofReal (D i j)) =
        ENNReal.ofReal (∑ j ∈ Finset.Ioi i,D i j) :=
      (ENNReal.ofReal_sum_of_nonneg (fun j _ => hD0 i j)).symm
    simp_rw [hrow]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => hD0 i j)),
      ← ENNReal.ofReal_mul hlam.le]
    apply ENNReal.ofReal_le_ofReal
    have hsplit : p.lam * (∑ i,∑ j ∈ Finset.Ioi i,D i j) =
        p.lam * (∑ i,∑ j ∈ Finset.Ioi i,∫ t in Icc 0 p.T,growingTransitionDensity p a Cs Cψ i j t) + QI := by
      rw [hQI, ws_Qint_eq ha hK0 hm]
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j hj => ?_))
      exact ws_D_integral ha hK0 (growingPairSet_measurable hm i j) (Finset.mem_Ioi.mp hj).ne
    rw [hsplit]
    have hh := hDbd p a ha hCs
    refine add_le_add ?_ le_rfl
    unfold L U V
    convert hh using 1 <;> ring
  have hCsum : ENNReal.ofReal p.lam*(∑ i : Fin n,∑ _j ∈ Finset.Ioi i,ENNReal.ofReal (2*Cθ*Cs)) ≤
      ENNReal.ofReal (2*Cθ*Cs*L) := by
    have hrow (i : Fin n) : (∑ _j ∈ Finset.Ioi i,ENNReal.ofReal (2*Cθ*Cs)) =
        ENNReal.ofReal (∑ _j ∈ Finset.Ioi i,2*Cθ*Cs) :=
      (ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)).symm
    simp_rw [hrow]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => Finset.sum_nonneg (fun _ _ => by positivity)),
      ← ENNReal.ofReal_mul hlam.le]
    apply ENNReal.ofReal_le_ofReal
    have hh := mul_le_mul_of_nonneg_left (pair_constants_sum_le ha.count (show 0 ≤ 2*Cθ*Cs by positivity)) hlam.le
    unfold L
    convert hh using 1 <;> ring
  have hpair (i j : Fin n) (hj : j ∈ Finset.Ioi i) :
      ENNReal.ofReal |Z i j| ≤ ENNReal.ofReal (2*Cθ*Cs)+ENNReal.ofReal Cθ*
        (ENNReal.ofReal (D i j)+ENNReal.ofReal (2*Cs)*(∫⁻ ρ,F i j ρ ∂μ)+
          ENNReal.ofReal (4*Cs)*(∫⁻ ρ,R i j ρ ∂μ)) :=
    ws_transition_pair ha hK0 hCψ hθ (Finset.mem_Ioi.mp hj).ne hm
  have htotal : ENNReal.ofReal (p.lam*|∑ i,∑ j ∈ Finset.Ioi i,Z i j|) ≤
      ENNReal.ofReal (2*Cθ*Cs*L)+ENNReal.ofReal Cθ*(ENNReal.ofReal (CD*Cs*(L+U+V)+QI)+
        ENNReal.ofReal (2*Cs)*ENNReal.ofReal (CF*budgetW p a p.T)+ENNReal.ofReal (4*Cs)*ENNReal.ofReal E) := by
    rw [ENNReal.ofReal_mul hlam.le]
    have htri : |∑ i,∑ j ∈ Finset.Ioi i,Z i j| ≤ ∑ i,∑ j ∈ Finset.Ioi i,|Z i j| :=
      (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum (fun i _ => Finset.abs_sum_le_sum_abs (Z i) (Finset.Ioi i)))
    calc
      _ ≤ ENNReal.ofReal p.lam*(∑ i,∑ j ∈ Finset.Ioi i,ENNReal.ofReal |Z i j|) := by
        apply mul_le_mul_of_nonneg_left _ bot_le
        refine (ENNReal.ofReal_le_ofReal htri).trans_eq ?_
        rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => abs_nonneg _))]
        exact Finset.sum_congr rfl (fun i _ => ENNReal.ofReal_sum_of_nonneg (fun j _ => abs_nonneg _))
      _ ≤ ENNReal.ofReal p.lam*(∑ i,∑ j ∈ Finset.Ioi i,
        (ENNReal.ofReal (2*Cθ*Cs)+ENNReal.ofReal Cθ*(ENNReal.ofReal (D i j)+
          ENNReal.ofReal (2*Cs)*(∫⁻ ρ,F i j ρ ∂μ)+ENNReal.ofReal (4*Cs)*(∫⁻ ρ,R i j ρ ∂μ)))) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (hpair i))) bot_le
      _ = ENNReal.ofReal p.lam*(∑ i : Fin n,∑ _j ∈ Finset.Ioi i,ENNReal.ofReal (2*Cθ*Cs)) +
        ENNReal.ofReal Cθ*(ENNReal.ofReal p.lam*(∑ i,∑ j ∈ Finset.Ioi i,ENNReal.ofReal (D i j))+
          ENNReal.ofReal (2*Cs)*(ENNReal.ofReal p.lam*(∑ i,∑ j ∈ Finset.Ioi i,∫⁻ ρ,F i j ρ ∂μ))+
          ENNReal.ofReal (4*Cs)*(ENNReal.ofReal p.lam*(∑ i,∑ j ∈ Finset.Ioi i,∫⁻ ρ,R i j ρ ∂μ))) := by
        simp_rw [Finset.mul_sum,mul_add,Finset.sum_add_distrib]
        simp_rw [Finset.mul_sum]
        simp only [mul_assoc,mul_left_comm,mul_comm]
      _ ≤ _ := add_le_add hCsum (mul_le_mul_of_nonneg_left
        (add_le_add (add_le_add hDsum (mul_le_mul_of_nonneg_left hFsum bot_le))
          (mul_le_mul_of_nonneg_left hRsum bot_le)) bot_le)
  have hreal : p.lam*|∑ i,∑ j ∈ Finset.Ioi i,Z i j| ≤
      2*Cθ*Cs*L+Cθ*(CD*Cs*(L+U+V)+QI+2*Cs*(CF*budgetW p a p.T)+4*Cs*E) := by
    apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
    rw [ENNReal.ofReal_add (by positivity) (by positivity),ENNReal.ofReal_mul hCθ.le,
      ENNReal.ofReal_add (by positivity) (by positivity),ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul (by positivity : 0 ≤ 2*Cs),ENNReal.ofReal_mul (by positivity : 0 ≤ 4*Cs)]
    exact htotal
  have hσ := ha.valid.2.2.2.2.2.2.1
  have hspec := ProfileFamily.spec p.N p.sigma ha.valid.2.2.2.2.2.1 hσ
  have hc : 0 ≤ corrC0 p := by
    unfold corrC0 profC0
    linarith [hspec.prim_nonneg (zero_le_one : (0:ℝ) ≤ 1)]
  have hc' : corrC0 p ≤ 2*ProfileFamily.Cg := by
    unfold corrC0 profC0
    have h1 := hspec.prim_le hCg.le hσ (zero_le_one : (0:ℝ) ≤ 1)
    have h2 : (1:ℝ)^(2-p.sigma)/(2-p.sigma) ≤ 1 := by
      rw [Real.one_rpow]; exact (div_le_one (by linarith)).2 (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left h2 hCg.le]
  change |(corrC0 p)*p.lam*(∑ i,∑ j ∈ Finset.Ioi i,Z i j)| ≤ _
  have hX : ws_X p a = L+U+V+E := by unfold ws_X L U V E; ring
  rw [hX,abs_mul,abs_mul,abs_of_nonneg hc,abs_of_nonneg hlam.le]
  have key : 2*Cθ*Cs*L+Cθ*(CD*Cs*(L+U+V)+2*Cs*(CF*budgetW p a p.T)+4*Cs*E) ≤ Cθ*(2+CD+2*CF+4)*Cs*(L+U+V+E) := by
    have hWU : budgetW p a p.T ≤ U := by unfold U; linarith
    have hS : 0 ≤ L+U+V+E := by positivity
    have h1 := mul_le_mul_of_nonneg_left (show L ≤ L+U+V+E by linarith) (by norm_num : (0:ℝ) ≤ 2)
    have h2 := mul_le_mul_of_nonneg_left (show L+U+V ≤ L+U+V+E by linarith) hCD.le
    have h3 := mul_le_mul_of_nonneg_left (show budgetW p a p.T ≤ L+U+V+E by linarith) (show 0 ≤ 2*CF by positivity)
    have h4 := mul_le_mul_of_nonneg_left (show E ≤ L+U+V+E by linarith) (by norm_num : (0:ℝ) ≤ 4)
    have hh := mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add h1 h2) h3) h4)
      (show 0 ≤ Cθ*Cs by positivity)
    convert hh using 1 <;> ring
  set C := ProfileFamily.Cg*(2*Cθ*(2+CD+2*CF+4)) with hC
  have hCQ : 2*ProfileFamily.Cg*Cθ ≤ C := by
    have h : 1 ≤ 2+CD+2*CF+4 := by linarith
    have h' := mul_le_mul_of_nonneg_left h (show 0 ≤ 2*ProfileFamily.Cg*Cθ by positivity)
    rw [hC]; nlinarith [h']
  calc
    _ ≤ (2*ProfileFamily.Cg)*(p.lam*|∑ i,∑ j ∈ Finset.Ioi i,Z i j|) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right hc' (by positivity)
    _ ≤ (2*ProfileFamily.Cg)*(2*Cθ*Cs*L+Cθ*(CD*Cs*(L+U+V)+QI+2*Cs*(CF*budgetW p a p.T)+4*Cs*E)) :=
      mul_le_mul_of_nonneg_left hreal (by positivity)
    _ = (2*ProfileFamily.Cg)*(2*Cθ*Cs*L+Cθ*(CD*Cs*(L+U+V)+2*Cs*(CF*budgetW p a p.T)+4*Cs*E))
        + (2*ProfileFamily.Cg*Cθ)*QI := by ring
    _ ≤ (2*ProfileFamily.Cg)*(Cθ*(2+CD+2*CF+4)*Cs*(L+U+V+E)) + C*QI :=
      add_le_add (mul_le_mul_of_nonneg_left key (by positivity)) (mul_le_mul_of_nonneg_right hCQ hQI0)
    _ = C*Cs*(L+U+V+E) + C*QI := by rw [hC]; ring

end ChaosF.Proofs
