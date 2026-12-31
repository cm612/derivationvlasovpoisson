module

public import RieszChaos.ProofsB.S5.S5Induction
public import RieszChaos.ProofsB.Cut.RepRowBackground
public import RieszChaos.ProofsB.Cut.RepRowLocalScales
public import RieszChaos.ProofsB.Cut.PathField

/-! # The tested iteration stays close with the background frozen after step n -/

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory Set Filter Topology
open scoped Real BigOperators ContDiff InnerProductSpace

theorem sge_det_tested_path_close_all
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    (flow : IndependentVlasovFlow α T f)
    {s C : ℝ} {N : ℕ} {Z : Config N}
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    (hd : (row.d : ℝ) < 1) (hN : 1 ≤ N)
    (hs : s ∈ Set.Icc (0 : ℝ) T) (hT : 0 ≤ T)
    (hC : 0 ≤ C) (hgood : PredictionGoodRow C α T f χ row flow s N Z)
    (hQ0 : PredictionScaledForceDerivInput α χ row N (signB row N) 1)
    (hQ1 : PredictionScaledForceDerivInput α χ row N (signBPrime row N) 1)
    (hEcontAll : ∀ k : Fin N, ContinuousOn
      (fun r : ℝ => rieszField α f (s + r)
        (position (independentPath flow.Φ s r (Z k))))
      (Set.Icc (0 : ℝ) (signH row N)))
    {i j start other : Fin N}
    (hstart : start = i ∨ start = j) (hother : other = i ∨ other = j)
    (hne : start ≠ other) {n : ℕ} (hn : 1 ≤ n)
    (hsmall : 36 * (hQ0.C 1) * C * predictionTarget row N 0 ≤ 1)
    (hεmaj : signBPrime row N *
      (2 * (2 * (signB row N / signBPrime row N) * (C * predictionTarget row N 0))) *
        (predictionP row + 1) ≤ signB row N / 2)
    (hsmall_fine : 18 * (hQ1.C 1) *
      (2 * (signB row N / signBPrime row N) * (C * predictionTarget row N 0)) ≤ 1)
    (hεmaj_fine : signBPrime row N *
      (2 * (2 * (signB row N / signBPrime row N) * (C * predictionTarget row N 0))) *
        (predictionP row + 1) ≤ signBPrime row N / 2)
    (hsmall_test1 : 36 * (hQ0.C 1) * (C * predictionTarget row N 1) ≤
      signB row N / signBPrime row N)
    (hεmaj_test : signBPrime row N *
      (2 * max
        (2 * (signB row N / signBPrime row N) * (C * predictionTarget row N 0))
        (2 * (C * predictionTarget row N 1))) *
        (predictionP row + 1) ≤ signB row N / 2) :
    ∀ t : ℕ,
      (∀ r ∈ Set.Icc (0 : ℝ) (signH row N),
        ‖scalePhase (signBPrime row N) (signH row N)
          (testedPath α χ row flow.Φ n s N i j start t r Z -
            independentPath flow.Φ s r (Z start))‖ ≤
          2 * (signB row N / signBPrime row N) * (C * predictionTarget row N 0)) ∧
      ContinuousOn (fun r : ℝ => testedPath α χ row flow.Φ n s N i j start t r Z)
        (Set.Icc (0 : ℝ) (signH row N)) := by
  let b : ℝ := signBPrime row N
  let h : ℝ := signH row N
  let bc : ℝ := signB row N
  let T0 : ℝ := C * predictionTarget row N 0
  let T1 : ℝ := C * predictionTarget row N 1
  let εc : ℝ := 2 * (bc / b) * T0
  let εf : ℝ := 2 * T1
  let εi : ℝ := max εc εf
  have hbpos : 0 < b := signBPrime_pos' row hN
  have hhpos : 0 < h := signH_pos'' row hN
  have hhle : h ≤ 1 := signH_le_one'' row hrow hN
  have hbcpos : 0 < bc := signB_pos' row hN
  have hT0nn : 0 ≤ T0 := by
    have htp : 0 < predictionTarget row N 0 := predictionTarget_pos row hrow hN 0
    exact mul_nonneg hC htp.le
  have hT1nn : 0 ≤ T1 := by
    have htp : 0 < predictionTarget row N 1 := predictionTarget_pos row hrow hN 1
    exact mul_nonneg hC htp.le
  have hεcnn : 0 ≤ εc := by
    have hr : 0 ≤ bc / b := div_nonneg hbcpos.le hbpos.le
    exact mul_nonneg (mul_nonneg (by norm_num) hr) hT0nn
  have hεfnn : 0 ≤ εf := by dsimp [εf]; positivity
  have hεinn : 0 ≤ εi := le_max_of_le_left hεcnn
  obtain ⟨hbg_close, hbg_cont⟩ := cut_repeat_background_final_row (flow := flow)
    (s := s) (C := C) (N := N) (Z := Z) hχ hrow hd hN hs hT hC hgood hQ0 hQ1
    hEcontAll hn hsmall hεmaj hsmall_fine hεmaj_fine
  have hbg_close' : ∀ k : Fin N, ∀ r ∈ Set.Icc (0 : ℝ) (signH row N),
      ‖scalePhase (signBPrime row N) (signH row N)
        (backgroundPath α χ row flow.Φ n s N i j n k r Z -
          independentPath flow.Φ s r (Z k))‖ ≤ εf := by
    intro k r hr
    simpa [εf, b, h, T1] using hbg_close k r hr
  have hset : predictionOmitIndex start other other = predictionIndexSet i j :=
    predictionOmitIndex_self_eq_predictionIndexSet hstart hother hne
  have htarget_nn : (0 : ℝ) ≤ (bc / b) * T0 :=
    mul_nonneg (div_nonneg hbcpos.le hbpos.le) hT0nn
  -- scalar closure of one tested step
  have hclose_step : (predictionRadii row N 0 / b) * T0 + 18 * (hQ0.C 1) * T0 * εi ≤
      2 * (bc / b) * T0 := by
    have hC1 : 0 ≤ hQ0.C 1 := hQ0.C_nonneg 1
    have hmax_le : 18 * (hQ0.C 1) * T0 * εi ≤ (bc / b) * T0 := by
      have hle_c : 18 * (hQ0.C 1) * T0 * εc ≤ (bc / b) * T0 := by
        have hsmall' : 36 * (hQ0.C 1) * T0 ≤ 1 := by
          simpa [T0, mul_assoc] using hsmall
        have h := mul_le_mul_of_nonneg_right hsmall' htarget_nn
        dsimp [εc]
        nlinarith [h]
      have hle_f : 18 * (hQ0.C 1) * T0 * εf ≤ (bc / b) * T0 := by
        have hs1 : 36 * (hQ0.C 1) * T1 ≤ bc / b := by
          simpa [T1, bc, b] using hsmall_test1
        have h := mul_le_mul_of_nonneg_left hs1 hT0nn
        dsimp [εf]
        nlinarith [h]
      rcases le_total εc εf with hcf | hfc
      · rw [show εi = εf from max_eq_right hcf]
        exact hle_f
      · rw [show εi = εc from max_eq_left hfc]
        exact hle_c
    rw [show predictionRadii row N 0 = bc by simp [predictionRadii, bc]]
    have hcoef : bc / b = bc / b := rfl
    nlinarith [hmax_le, htarget_nn]
  intro t
  induction t with
  | zero =>
    constructor
    · intro r hr
      rw [show testedPath α χ row flow.Φ n s N i j start 0 r Z =
          independentPath flow.Φ s r (Z start) from rfl]
      simp only [sub_self]
      simp only [scalePhase_zero, norm_zero, b, h, bc, T0]
      exact hεcnn
    · change ContinuousOn (fun r : ℝ => independentPath flow.Φ s r (Z start))
        (Set.Icc (0 : ℝ) (signH row N))
      exact continuousOn_independentPath flow.characteristic hs hT hhle (Z start)
  | succ t ih =>
    obtain ⟨hclose_ih, hcont_ih⟩ := ih
    constructor
    · intro r hr
      let γ : Fin N → ℝ → Phase := fun k r =>
        if k = start then testedPath α χ row flow.Φ n s N i j start t r Z
        else backgroundPath α χ row flow.Φ n s N i j n k r Z
      have hγcont : ∀ k : Fin N, ContinuousOn (γ k) (Set.Icc (0 : ℝ) h) := by
        intro k
        by_cases hk : k = start
        · simp only [γ, if_pos hk]
          exact hcont_ih
        · simp only [γ, if_neg hk]
          exact hbg_cont k
      have hγclose : ∀ k : Fin N, ∀ r' ∈ Set.Icc (0 : ℝ) (signH row N),
          ‖scalePhase (signBPrime row N) (signH row N)
            (γ k r' - independentPath flow.Φ s r' (Z k))‖ ≤ εi := by
        intro k r' hr'
        by_cases hk : k = start
        · have hcl := hclose_ih r' hr'
          have hle' : εc ≤ εi := le_max_left _ _
          rw [show γ k r' = testedPath α χ row flow.Φ n s N i j start t r' Z by
            simp [γ, hk]]
          simpa [hk] using hcl.trans hle'
        · have hcl := hbg_close' k r' hr'
          have hle' : εf ≤ εi := le_max_right _ _
          rw [show γ k r' = backgroundPath α χ row flow.Φ n s N i j n k r' Z by
            simp [γ, hk]]
          exact hcl.trans hle'
      have hstep := cut_repeat_update_step_row (flow := flow) (s := s) (C := C)
        (N := N) (Z := Z) hχ hrow hd hN hs hT hC hgood 0 hQ0 start other other
        γ hγcont (u := r) (ε := εi) hr hεinn hγclose
        (by simpa [predictionRadii_zero, εi, εc, εf, b, h, bc, T0, T1] using hεmaj_test)
        (hEcontAll start)
      -- rewrite the update to the tested successor
      have hsucc := testedPath_succ_eq α χ row flow.Φ n s N i j start t r Z
      rw [hsucc]
      have hset' : predictionOmitIndex start other other = predictionIndexSet i j := hset
      rw [← hset']
      have hfun : (fun r' => ((N : ℝ)⁻¹) • ∑ p' ∈ predictionOmitIndex start other other,
          predictionQ α χ row N (predictionRadii row N 0)
            (position (γ start r' - γ p' r'))
            (velocity (γ start r' - γ p' r'))) =
          fun r' => ((N : ℝ)⁻¹) • ∑ p' ∈ predictionOmitIndex start other other,
          predictionQ α χ row N (predictionRadii row N 0)
            (position (testedPath α χ row flow.Φ n s N i j start t r' Z -
              backgroundPath α χ row flow.Φ n s N i j n p' r' Z))
            (velocity (testedPath α χ row flow.Φ n s N i j start t r' Z -
              backgroundPath α χ row flow.Φ n s N i j n p' r' Z)) := by
        funext r'
        congr 1
        refine Finset.sum_congr rfl ?_
        intro p' hp'
        have hp'_ne_start : p' ≠ start := by
          intro h
          have hmem := (mem_predictionOmitIndex.mp hp')
          exact hmem.1 h
        have hγs : γ start r' = testedPath α χ row flow.Φ n s N i j start t r' Z := by
          simp [γ]
        have hγp : γ p' r' = backgroundPath α χ row flow.Φ n s N i j n p' r' Z := by
          simp [γ, hp'_ne_start]
        rw [hγs, hγp]
      have hstep' := hstep
      rw [hfun] at hstep'
      have hstep_mem := hstep'
      simp only [predictionRadii_zero, T0, b, h, bc] at hstep_mem
      refine hstep_mem.trans ?_
      simpa [εc, εi, b, h, bc, T0, T1, predictionRadii_zero] using hclose_step
    · -- continuity of the tested successor
      let S : Finset (Fin N) := predictionIndexSet i j
      let rhs : ℝ → Pos := fun r => ((N : ℝ)⁻¹) • ∑ k ∈ S,
        predictionQ α χ row N (signB row N)
          (position (testedPath α χ row flow.Φ n s N i j start t r Z -
            backgroundPath α χ row flow.Φ n s N i j n k r Z))
          (velocity (testedPath α χ row flow.Φ n s N i j start t r Z -
            backgroundPath α χ row flow.Φ n s N i j n k r Z))
      have hrhs : ContinuousOn rhs (Set.Icc (0 : ℝ) h) := by
        have hQsum : ContinuousOn (fun r : ℝ => ∑ k ∈ S,
            predictionQ α χ row N (signB row N)
              (position (testedPath α χ row flow.Φ n s N i j start t r Z -
                backgroundPath α χ row flow.Φ n s N i j n k r Z))
              (velocity (testedPath α χ row flow.Φ n s N i j start t r Z -
                backgroundPath α χ row flow.Φ n s N i j n k r Z)))
            (Set.Icc (0 : ℝ) h) := by
          refine continuousOn_finsetSum S (fun k hk => ?_)
          exact continuousOn_predictionQ_comp hχ (hcont_ih.sub (hbg_cont k))
        have hsm := continuousOn_smul_const_fun hQsum (N : ℝ)⁻¹
        simpa [rhs, S] using hsm
      have hintcont := continuousOn_integralUpdate rhs (Z start) hhpos.le hrhs
      simpa [testedPath, rhs, S] using hintcont

theorem sge_det_close_sgc_all {α T : ℝ} {f : ℝ → Phase → ℝ}
    {χ : ℝ → ℝ} {row : ScalesRow} (flow : IndependentVlasovFlow α T f)
    (hα : IsRieszExponent α) (hf : SgcPath α T f) (hχ : SmoothCutoff χ)
    (hrow : IsSignScaleRow row) (hd : (row.d : ℝ) ≤ 2 - α) :
    ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc 0 T, ∀ n : ℕ, 0 < n →
      ∀ (i j : Fin N) (Z : Config N), i ≠ j → PredictionGoodRow 1 α T f χ row flow s N Z →
      let b := signBPrime row N
      let h := signH row N
      let e₀ := 2 * (signB row N / b) * predictionTarget row N 0
      let e₁ := 2 * predictionTarget row N 1
      let P := fun k t u => testedPath α χ row flow.Φ n s N i j k t u Z
      let A := fun t k u => backgroundPath α χ row flow.Φ n s N i j t k u Z
      let I := fun k u => independentPath flow.Φ s u (Z k)
      (∀ k : Fin N, (k = i ∨ k = j) → ∀ t : ℕ,
        (∀ u ∈ Icc 0 h, ‖scalePhase b h (P k t u - I k u)‖ ≤ e₀) ∧
        ContinuousOn (P k t) (Icc 0 h)) ∧
      (∀ t : ℕ, t < n →
        (∀ (k : Fin N) u, u ∈ Icc 0 h → ‖scalePhase b h (A t k u - I k u)‖ ≤ e₀) ∧
        ∀ k : Fin N, ContinuousOn (A t k) (Icc 0 h)) ∧
      ((∀ (k : Fin N) u, u ∈ Icc 0 h → ‖scalePhase b h (A n k u - I k u)‖ ≤ e₁) ∧
        ∀ k : Fin N, ContinuousOn (A n k) (Icc 0 h)) := by
  have hd1 : (row.d : ℝ) < 1 := by
    rcases hrow with rfl | rfl <;> norm_num [scalesRowSubcritical, scalesRowCoulomb]
  filter_upwards [cut_repeat_eventually_local_smallness_bundle row hrow
    (M := forceOrderOneMajorant α χ hχ row) (C := 1) zero_le_one, eventually_ge_atTop (1 : ℕ)] with N hsmall hN
  intro s hs n hn i j Z hij hgood b h e₀ e₁ P A I
  have hh1 : h ≤ 1 := signH_le_one'' row hrow hN
  let Q₀ := orderOneForceDerivInputSignB hα hχ row hrow hd1 hd hN
  let Q₁ := orderOneForceDerivInputSignBPrime hα hχ row hrow hd1 hd hN
  have hCQ := orderOneForceDerivInputs_C_one hα hχ row hrow hd1 hd hN
  have hsml : cut_repeat_LocalSmallnessCore row N 1 (Q₀.C 1) (Q₁.C 1) := by
    simpa only [Q₀, Q₁, hCQ.1, hCQ.2] using hsmall
  have hfield (k : Fin N) : ContinuousOn (fun t =>
      rieszField α f (s + t) (position (independentPath flow.Φ s t (Z k)))) (Icc 0 h) := by
    let F := fun t => (s + t, position (independentPath flow.Φ s t (Z k)))
    have hF : ContinuousOn F (Icc 0 h) :=
      (continuous_const.add continuous_id).continuousOn.prodMk
        (continuous_fst.comp_continuousOn
          (continuousOn_independentPath flow.characteristic hs hf.hT.le hh1 (Z k)))
    have hmaps : MapsTo F (Icc 0 h) (profileTimeInterval T ×ˢ (univ : Set Pos)) := by
      intro t ht
      exact ⟨⟨add_nonneg hs.1 ht.1, by linarith [hs.2, ht.2]⟩, mem_univ _⟩
    exact (cut_path_field_continuous hf flow).comp hF hmaps
  refine ⟨?_, ?_, ?_⟩
  · have hc (k l : Fin N) (hk : k = i ∨ k = j) (hl : l = i ∨ l = j) (hkl : k ≠ l) :=
      sge_det_tested_path_close_all (flow := flow) hχ hrow hd1 hN hs hf.hT.le (C := 1)
        zero_le_one hgood Q₀ Q₁ hfield hk hl hkl hn
        hsml.1 hsml.2.1 hsml.2.2.1 hsml.2.2.2.1 hsml.2.2.2.2.1 hsml.2.2.2.2.2.1
    intro k hk t
    rcases hk with hki | hkj
    · subst k
      simpa only [one_mul] using hc i j (Or.inl rfl) (Or.inr rfl) hij t
    · subst k
      simpa only [one_mul] using hc j i (Or.inr rfl) (Or.inl rfl) hij.symm t
  · simpa only [one_mul] using
      cut_repeat_background_coarse_row (flow := flow) (i := i) (j := j) hχ hrow hd1 hN hs
        hf.hT.le (C := 1) zero_le_one hgood Q₀ hfield n hsml.1 hsml.2.1
  · simpa only [one_mul] using
      cut_repeat_background_final_row (flow := flow) (i := i) (j := j) hχ hrow hd1 hN hs
        hf.hT.le (C := 1) zero_le_one hgood Q₀ Q₁ hfield hn
        hsml.1 hsml.2.1 hsml.2.2.1 hsml.2.2.2.1

#print axioms sge_det_tested_path_close_all
#print axioms sge_det_close_sgc_all

end RieszChaos.ProofsB
