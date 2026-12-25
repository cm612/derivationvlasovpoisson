module
public import RepulsiveChaos.Stress.Rest.Removable.TransitionGatedFrozen
public import RepulsiveChaos.Stress.Rest.Removable.TransitionMeasurable
public import RepulsiveChaos.Stress.Rest.Removable.TransitionJumpCount

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos.StressRest
open MeasureTheory Set Filter Topology Classical
open scoped ENNReal
open StressChord

set_option maxHeartbeats 2000000 in
/-- Pair version of G9, with the member interval transferred to the whole
physical level budget. Deep fast and retained excursions are disjoint. -/
theorem gated_transition_pair {n m : ℕ} {p : StressParams}
    (a : StressPaths n) (ha : StressData p a)
    {Tn : ℝ} {c : Fin m → Phase} {β : Fin m → Phase → ℝ} {Cs Jc : ℝ}
    (ρm : Fin m → ℝ) (hρm : ∀ α, ρm α ∈ Icc 0 p.T) (hP : Packed p Tn c β Cs Jc)
    {Cψ Cθ : ℝ} (hCψ : ∀ w : Pos, ‖fderiv ℝ stressPsi w‖ ≤ Cψ)
    (hθ : ∀ r, 0 ≤ deriv stressTheta r ∧ deriv stressTheta r ≤ Cθ)
    {i j : Fin n} (hij : i ≠ j) {MList : ℝ → Finset (Fin n)} (hm : GrowingList p MList) :
    ENNReal.ofReal |∫ t in Icc 0 p.T,(growingPairSet MList p.T i j).indicator
      (fun t => deriv stressTheta (relR a t i j)*inner ℝ (relN a t i j) (relV a t i j)*scalarK (gatedSum Tn c ρm β) a t i j) t| ≤
      ENNReal.ofReal (2*Cθ*Cs)+ENNReal.ofReal Cθ*
        (ENNReal.ofReal (∫ t in Icc 0 p.T,growingTransitionDensity p a Cs Cψ i j t)+
          ENNReal.ofReal (2*Cs)*(∫⁻ ρ in Icc (1/2:ℝ) 1,fastLevel a 1 p.T ρ i j)+
          ENNReal.ofReal (4*Cs)*(∫⁻ ρ in Icc (1/2:ℝ) 1,
            pairLevel a growingProj 1 p.T ρ growingEmptyFrames i j)+
          ENNReal.ofReal (∑ α, if i ∈ MList (ρm α) ∧ j ∈ MList (ρm α) then
            stressMu (relR a (ρm α) i j)*bumpHessSize Tn (c α) (β α) a (ρm α) i j else 0)) := by
  have hT := ha.valid.2.2.1
  have hTmem : p.T ∈ Icc 0 p.T := ⟨hT,le_rfl⟩
  have hCs : 0 ≤ Cs := le_trans (norm_nonneg _) (velHess_norm_le hT (hP.2.1 ∅) ⟨le_rfl,hT⟩ 0)
  have hCψ0 : 0 ≤ Cψ := le_trans (norm_nonneg _) (hCψ 0)
  let S := growingPairSet MList p.T i j
  let K0 := fun t => scalarK (gatedSum Tn c ρm β) a t i j
  let K := fun t => K0 (restClamp p.T t)
  have hK (t : ℝ) (ht : t ∈ Icc 0 p.T) : K t = K0 t := by simp [K,restClamp_eq ht]
  let Jα := fun α => bumpHessSize Tn (c α) (β α) a (ρm α) i j
  let J := ∑ α, if i ∈ MList (ρm α) ∧ j ∈ MList (ρm α) then
    stressMu (relR a (ρm α) i j)*Jα α else 0
  have hJα (α : Fin m) : 0 ≤ Jα α := bumpHessSize_nonneg _ _ _ _ _ _ _
  have hJ : 0 ≤ J := by
    apply Finset.sum_nonneg
    intro α _
    split_ifs
    · exact mul_nonneg (stressMu_pos_le_one _).1.le (hJα α)
    · exact le_rfl
  let D := growingTransitionDensity p a Cs Cψ i j
  let M := ∫ t in Icc 0 p.T,D t
  let μ := volume.restrict (Icc (1/2:ℝ) 1)
  let V := fun ρ => ENNReal.ofReal (2*Cs)*fastLevel a 1 p.T ρ i j +
    ENNReal.ofReal (4*Cs)*pairLevel a growingProj 1 p.T ρ growingEmptyFrames i j
  have hD := growingTransitionDensity_integrable a ha Cs Cψ hij
  have hD0 : ∀ t, 0 ≤ D t := growingTransitionDensity_nonneg a ha.valid hCs hCψ0 i j
  have hM : 0 ≤ M := integral_nonneg hD0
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
    let W0 (ρ : ℝ) (e : ℝ × ℝ) : ℝ≥0∞ :=
      ENNReal.ofReal (2*Cs)*(if DeepExcursion (fun t => scaledR a 1 t i j) (1*p.T) ρ e ∧
        (1 < ‖scaledW a 1 e.1 i j‖ ∨ 1 < ‖scaledW a 1 e.2 i j‖) then 1 else 0) +
      ENNReal.ofReal (4*Cs)*(if retainedExcursion a 1 p.T ρ i j e then
        ENNReal.ofReal (excursionDirection a 1 i j e+excursionAffine a growingProj 1 growingEmptyFrames i j e) else 0)
    have hW0 (ρ : ℝ) : (∑' e, W0 ρ e) = V ρ := by
      unfold W0 V fastLevel pairLevel
      rw [ENNReal.tsum_add,ENNReal.tsum_mul_left,ENNReal.tsum_mul_left]
    let Q (e : ℝ × ℝ) := ∑ α, if e.1 < ρm α ∧ ρm α ≤ e.2 then Jα α else 0
    have hQ (e : ℝ × ℝ) : 0 ≤ Q e := by
      apply Finset.sum_nonneg
      intro α _
      split_ifs
      · exact hJα α
      · exact le_rfl
    let Wj (ρ : ℝ) (e : ℝ × ℝ) : ℝ≥0∞ :=
      if CompleteExcursion r p.T ρ e ∧ l ≤ e.1 then
        ∑ α, if e.1 < ρm α ∧ ρm α ≤ e.2 then ENNReal.ofReal (Jα α) else 0 else 0
    let W (ρ : ℝ) (e : ℝ × ℝ) : ℝ≥0∞ := W0 ρ e+Wj ρ e
    have hWj (ρ : ℝ) (e : ℝ × ℝ) (hc : CompleteExcursion r p.T ρ e) (hl : l ≤ e.1) :
        Wj ρ e = ENNReal.ofReal (Q e) := by
      unfold Wj Q
      rw [if_pos ⟨hc,hl⟩,ENNReal.ofReal_sum_of_nonneg]
      · apply Finset.sum_congr rfl
        intro α _
        split_ifs <;> simp
      · intro α _
        split_ifs
        · exact hJα α
        · exact le_rfl
    have hJbound : (∑ α, if l < ρm α ∧ r (ρm α) ≤ 1 then ENNReal.ofReal (Jα α) else 0) ≤
        ENNReal.ofReal J := by
      unfold J
      rw [ENNReal.ofReal_sum_of_nonneg]
      · apply Finset.sum_le_sum
        intro α _
        by_cases h : l < ρm α ∧ r (ρm α) ≤ 1
        · have hpres := pairSet_present_at hm i j (hρm α) hne h.1
          have hrad : relR a (ρm α) i j ≤ 1 := by rw [← he _ (hρm α)]; exact h.2
          rw [if_pos h,if_pos hpres,stressMu_eq_one_of_le hrad,one_mul]
        · rw [if_neg h]
          exact bot_le
      · intro α _
        split_ifs
        · exact mul_nonneg (stressMu_pos_le_one _).1.le (hJα α)
        · exact le_rfl
    have hWbound : ∀ᵐ ρ ∂μ, (∑' e,W ρ e) ≤ V ρ+ENNReal.ofReal J := by
      filter_upwards [suffix_jump_count_le (l:=l) hT hr ρm (fun α => ENNReal.ofReal (Jα α))] with ρ hρ
      unfold W
      rw [ENNReal.tsum_add,hW0]
      exact add_le_add le_rfl (hρ.trans hJbound)
    have hinc (ρ : ℝ) (hρ : ρ ∈ Icc (1/2:ℝ) 1) (e : ℝ × ℝ)
        (hc : CompleteExcursion r p.T ρ e) (hle : l ≤ e.1) :
        ENNReal.ofReal |K e.2-K e.1| ≤ ENNReal.ofReal (∫ t in Ioo e.1 e.2,D t)+W ρ e := by
      have hc' := (complete_congr_interval he e).1 hc
      have h1 : e.1 ∈ Icc 0 p.T := ⟨hc.1,hc.2.1.le.trans hc.2.2.1⟩
      have h2 : e.2 ∈ Icc 0 p.T := ⟨hc.1.trans hc.2.1.le,hc.2.2.1⟩
      rw [hK _ h1,hK _ h2]
      by_cases hdeep : DeepExcursion (fun t => relR a t i j) p.T ρ e
      · have hd' : DeepExcursion (fun t => scaledR a 1 t i j) (1*p.T) ρ e := by
          simpa [scaledR] using hdeep
        by_cases hf : 1 < ‖scaledW a 1 e.1 i j‖ ∨ 1 < ‖scaledW a 1 e.2 i j‖
        · have hcap : |K0 e.2-K0 e.1| ≤ 2*Cs := by
            have hh := abs_sub_le (K0 e.2) 0 (K0 e.1)
            simp only [sub_zero,zero_sub,abs_neg] at hh
            exact hh.trans (by linarith [gated_scalar_cap a ha hP ρm h1 i j, gated_scalar_cap a ha hP ρm h2 i j])
          have hW' : ENNReal.ofReal (2*Cs) ≤ W ρ e := by
            unfold W
            apply le_add_right
            unfold W0
            simp only [hd',hf,and_self,if_true,mul_one]
            exact le_add_right le_rfl
          exact (ENNReal.ofReal_le_ofReal hcap).trans (hW'.trans (le_add_left le_rfl))
        · have hret : retainedExcursion a 1 p.T ρ i j e := by
            exact ⟨hd',le_of_not_gt (fun h => hf (Or.inl h)),le_of_not_gt (fun h => hf (Or.inr h))⟩
          have hb := gated_scalar_deep_variation a ha hP ρm hCψ hij hρ.2 hc'
          have hdir0 : 0 ≤ excursionDirection a 1 i j e := Real.sqrt_nonneg _
          have hDint : 0 ≤ ∫ t in Ioo e.1 e.2,D t := integral_nonneg hD0
          refine (ENNReal.ofReal_le_ofReal hb).trans ?_
          rw [ENNReal.ofReal_add (add_nonneg hDint (mul_nonneg (by positivity) hdir0)) (hQ e),
            ENNReal.ofReal_add hDint (mul_nonneg (by positivity) hdir0),
            ENNReal.ofReal_mul (by positivity : 0 ≤ 4*Cs)]
          unfold W
          rw [hWj ρ e hc hle]
          rw [add_assoc]
          apply add_le_add le_rfl
          apply add_le_add _ le_rfl
          unfold W0
          simp only [hret,if_true,growingEmpty_affine_zero,add_zero]
          exact le_add_left le_rfl
      · have hb := gated_scalar_shallow_variation a ha hP ρm hCψ hij hρ hc' hdeep
        have hsum : (∑ α, if e.1 < ρm α ∧ ρm α ≤ e.2 then
          |scalarK (bumpIn Tn (c α) (β α)) a (ρm α) i j| else 0) ≤ Q e := by
          unfold Q
          apply Finset.sum_le_sum
          intro α _
          split_ifs
          · exact scalarK_bump_le_hessSize a hP α _ i j
          · exact le_rfl
        refine (ENNReal.ofReal_le_ofReal (hb.trans (add_le_add le_rfl hsum))).trans ?_
        rw [ENNReal.ofReal_add (integral_nonneg hD0) (hQ e)]
        unfold W
        rw [hWj ρ e hc hle]
        exact add_le_add le_rfl (le_add_left le_rfl)
    have hlevel := suffix_level_abs_bound (l:=l) (I:=K) hT hr hD hD0 W hinc
    let V' := fun ρ => V ρ+ENNReal.ofReal J
    have hlevel' : ∀ᵐ ρ ∂μ,
        ENNReal.ofReal |∑' e : ℝ × ℝ, if CompleteExcursion r p.T ρ e ∧ l ≤ e.1 then K e.2-K e.1 else 0| ≤
          ENNReal.ofReal M+V' ρ := by
      filter_upwards [hlevel,hWbound] with ρ hh hw
      exact hh.trans (add_le_add le_rfl hw)
    have hb := suffix_integral_le_measurable (I:=K) (CI:=Cs) hl' hr (gated_scalar_clamp_measurable a ha hP ρm hij)
      (fun t ht => by rw [hK t ht]; exact gated_scalar_cap a ha hP ρm ht i j)
      hθ hM V' (hVm.add aemeasurable_const) hlevel'
    have hEq : (∫ t in Icc l p.T, deriv stressTheta (r t)*deriv r t*K t) =
        ∫ t in Icc l p.T,deriv stressTheta (relR a t i j)*inner ℝ (relN a t i j) (relV a t i j)*K0 t := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro t ht
      have ht' : t ∈ Icc 0 p.T := ⟨hl'.1.trans ht.1,ht.2⟩
      change deriv stressTheta (r t)*deriv r t*K t = _
      rw [he t ht',hdr t ht',hK t ht']
    change ENNReal.ofReal |∫ t in Icc l p.T,deriv stressTheta (r t)*deriv r t*K t| ≤ _ at hb
    rw [hEq] at hb
    have hVint : (∫⁻ ρ,V' ρ ∂μ) ≤
        (∫⁻ ρ,V ρ ∂μ) + ENNReal.ofReal J := by
      unfold V'
      rw [lintegral_add_left' hVm,lintegral_const]
      have hvol : μ univ ≤ 1 := by unfold μ; simp [Real.volume_Icc]
      exact add_le_add le_rfl ((mul_le_mul_of_nonneg_left hvol bot_le).trans_eq (mul_one _))
    have hb := hb.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add le_rfl hVint) bot_le))
    unfold V at hb
    have hfmeas : AEMeasurable (fun ρ => ENNReal.ofReal (2*Cs)*fastLevel a 1 p.T ρ i j) μ := aemeasurable_const.mul hFm
    rw [lintegral_add_left' hfmeas,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at hb
    rw [indicator_setIntegral_eq (growingPairSet_measurable hm i j)
      (fun _ ht => ht.1) hsub hcov]
    simpa only [add_assoc] using hb
  · have hS : S = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    change ENNReal.ofReal |∫ t in Icc 0 p.T,S.indicator _ t| ≤ _
    rw [hS,Set.indicator_empty]
    simp

end RepulsiveChaos.StressRest
