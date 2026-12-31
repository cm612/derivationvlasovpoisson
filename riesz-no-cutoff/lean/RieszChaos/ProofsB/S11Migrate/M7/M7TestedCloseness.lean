module

public import RieszChaos.ProofsB.Cut.SwcSgcCloseness
public import RieszChaos.ProofsB.S5.FiniteStep.S5FiniteStepBasic
public import RieszChaos.ProofsB.S11Migrate.M7.M7TestedStep

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Real BigOperators ContDiff InnerProductSpace

namespace RieszChaos.ProofsB.S11Migrate.M7

open RieszChaos
open RieszChaos.ProofsB

/-- The omission set with the tested start `i` and `j` repeated equals the
prediction index set, also in the diagonal case `i = j`. -/
lemma m7_predictionOmitIndex_i_j_j (N : ℕ) (i j : Fin N) :
    predictionOmitIndex i j j = predictionIndexSet i j := by
  ext l
  simp only [predictionOmitIndex, predictionIndexSet, Finset.mem_filter,
    Finset.mem_erase, Finset.mem_univ, and_true]
  tauto

/-- Stationary induction for the tested iterates: the closeness estimate to
the independent path is uniform in the iterate number, with no `t ≤ n`
restriction.  This strengthens `cut_swc_sgc_all_closeness_row` (tested part)
by observing that the single-step closure is independent of `t` and `n`. -/
theorem m7_paths_close_all_row
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    (flow : IndependentVlasovFlow α T f)
    (hα : IsRieszExponent α) (hf : SgcPath α T f) (hχ : SmoothCutoff χ)
    (hrow : IsSignScaleRow row) (hdα : (row.d : ℝ) ≤ 2 - α)
    {N : ℕ} (hN : 1 ≤ N) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    {n : ℕ} (i j : Fin N) (Z : Config N)
    (hgood : PredictionGoodRow 1 α T f χ row flow s N Z)
    (hcore : cut_repeat_LocalSmallnessCore row N 1
      (forceOrderOneMajorant α χ hχ row)
      (forceOrderOneMajorant α χ hχ row)) :
    (∀ t : ℕ, ∀ r ∈ Set.Icc (0 : ℝ) (signH row N),
      ‖scalePhase (signBPrime row N) (signH row N)
        (testedPath α χ row flow.Φ n s N i j i t r Z -
          independentPath flow.Φ s r (Z i))‖ ≤
        2 * (signB row N / signBPrime row N) * predictionTarget row N 0) ∧
    (∀ k : Fin N, ∀ r ∈ Set.Icc (0 : ℝ) (signH row N),
      ‖scalePhase (signBPrime row N) (signH row N)
        (backgroundPath α χ row flow.Φ n s N i j n k r Z -
          independentPath flow.Φ s r (Z k))‖ ≤
        2 * predictionTarget row N 1) := by
  let b : ℝ := signBPrime row N
  let h : ℝ := signH row N
  let bc : ℝ := signB row N
  let T0 : ℝ := predictionTarget row N 0
  let T1 : ℝ := predictionTarget row N 1
  let εc : ℝ := 2 * (bc / b) * T0
  let εf : ℝ := 2 * T1
  let εi : ℝ := max εc εf
  have hT : 0 ≤ T := hf.hT.le
  have hh1 : h ≤ 1 := by simpa [h] using signH_le_one'' row hrow hN
  have hbpos : 0 < b := by simpa [b] using signBPrime_pos' row hN
  have hhpos : 0 < h := by simpa [h] using signH_pos'' row hN
  have hbcpos : 0 < bc := by simpa [bc] using signB_pos' row hN
  have hT0pos : 0 < T0 := by
    simpa [T0] using predictionTarget_pos row hrow hN 0
  have hT1pos : 0 < T1 := by
    simpa [T1] using predictionTarget_pos row hrow hN 1
  have hT0nn : 0 ≤ T0 := hT0pos.le
  have hT1nn : 0 ≤ T1 := hT1pos.le
  have hεcnn : 0 ≤ εc := by
    have hr : 0 ≤ bc / b := div_nonneg hbcpos.le hbpos.le
    dsimp [εc]
    exact mul_nonneg (mul_nonneg (by norm_num) hr) hT0nn
  have hεfnn : 0 ≤ εf := by dsimp [εf]; positivity
  have hεinn : 0 ≤ εi := le_max_of_le_left hεcnn
  have hd : (row.d : ℝ) < 1 := by
    rcases hrow with rfl | rfl <;> norm_num [scalesRowSubcritical, scalesRowCoulomb]
  let Q0 := orderOneForceDerivInputSignB hα hχ row hrow hd hdα hN
  let Q1 := orderOneForceDerivInputSignBPrime hα hχ row hrow hd hdα hN
  have hCQ := orderOneForceDerivInputs_C_one hα hχ row hrow hd hdα hN
  have hCQ0 : Q0.C 1 = forceOrderOneMajorant α χ hχ row := hCQ.1
  have hCQ1 : Q1.C 1 = forceOrderOneMajorant α χ hχ row := hCQ.2
  have hsmall : 36 * (Q0.C 1) * 1 * predictionTarget row N 0 ≤ 1 := by
    simpa [hCQ0] using hcore.1
  have hεmaj : signBPrime row N *
      (2 * (2 * (signB row N / signBPrime row N) *
        (1 * predictionTarget row N 0))) * (predictionP row + 1) ≤
      signB row N / 2 := hcore.2.1
  have hsmall_fine : 18 * (Q1.C 1) *
      (2 * (signB row N / signBPrime row N) *
        (1 * predictionTarget row N 0)) ≤ 1 := by
    simpa [hCQ1] using hcore.2.2.1
  have hεmaj_fine : signBPrime row N *
      (2 * (2 * (signB row N / signBPrime row N) *
        (1 * predictionTarget row N 0))) * (predictionP row + 1) ≤
      signBPrime row N / 2 := hcore.2.2.2.1
  have hsmall_test1 : 36 * (Q0.C 1) * (1 * predictionTarget row N 1) ≤
      signB row N / signBPrime row N := by
    simpa [hCQ0] using hcore.2.2.2.2.1
  have hεmaj_test : signBPrime row N *
      (2 * max
        (2 * (signB row N / signBPrime row N) *
          (1 * predictionTarget row N 0))
        (2 * (1 * predictionTarget row N 1))) *
      (predictionP row + 1) ≤ signB row N / 2 := hcore.2.2.2.2.2.1
  have hEcontAll : ∀ k : Fin N, ContinuousOn
      (fun r : ℝ => rieszField α f (s + r)
        (position (independentPath flow.Φ s r (Z k))))
      (Set.Icc (0 : ℝ) (signH row N)) := by
    intro k
    let F := fun r => (s + r, position (independentPath flow.Φ s r (Z k)))
    have hF : ContinuousOn F (Set.Icc (0 : ℝ) (signH row N)) :=
      (continuous_const.add continuous_id).continuousOn.prodMk
        (continuous_fst.comp_continuousOn
          (continuousOn_independentPath flow.characteristic hs hT (by simpa [h] using hh1) (Z k)))
    have hmaps : MapsTo F (Set.Icc (0 : ℝ) (signH row N))
        (profileTimeInterval T ×ˢ (univ : Set Pos)) := by
      intro r hr
      exact ⟨⟨add_nonneg hs.1 hr.1, by linarith [hs.2, hr.2, hh1]⟩, mem_univ _⟩
    exact (cut_path_field_continuous hf flow).comp hF hmaps
  -- closeness of the final background iterate to the independent path
  have hbgclose : ∀ k : Fin N, ∀ r ∈ Set.Icc (0 : ℝ) (signH row N),
      ‖scalePhase b h (backgroundPath α χ row flow.Φ n s N i j n k r Z -
        independentPath flow.Φ s r (Z k))‖ ≤ εf := by
    intro k r hr
    by_cases hn : n = 0
    · subst hn
      have hzero : backgroundPath α χ row flow.Φ 0 s N i j 0 k r Z =
          independentPath flow.Φ s r (Z k) := rfl
      rw [hzero, sub_self, scalePhase_zero, norm_zero]
      exact hεfnn
    · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
      have hres := cut_repeat_background_final_row (flow := flow) (s := s) (C := 1)
        (N := N) (Z := Z) (i := i) (j := j) hχ hrow hd hN hs hT zero_le_one hgood
        Q0 Q1 hEcontAll hn1
        hsmall hεmaj hsmall_fine hεmaj_fine
      have hcl := hres.1 k r hr
      simpa [εf, b, h, T1] using hcl
  have hbgcont : ∀ k : Fin N, ContinuousOn
      (fun r : ℝ => backgroundPath α χ row flow.Φ n s N i j n k r Z)
      (Set.Icc (0 : ℝ) (signH row N)) := fun k =>
    continuousOn_backgroundPath_all flow.characteristic hχ hrow hN hs hT n i j Z n k
  -- scalar closure of one tested step
  have hclose_step : (predictionRadii row N 0 / b) * T0 +
      18 * (Q0.C 1) * T0 * εi ≤ 2 * (bc / b) * T0 := by
    have hC1 : 0 ≤ Q0.C 1 := Q0.C_nonneg 1
    have hmax_le : 18 * (Q0.C 1) * T0 * εi ≤ (bc / b) * T0 := by
      have hle_c : 18 * (Q0.C 1) * T0 * εc ≤ (bc / b) * T0 := by
        have hsmall' : 36 * (Q0.C 1) * T0 ≤ 1 := by
          simpa [T0, mul_assoc] using hsmall
        have htarget_nn : 0 ≤ (bc / b) * T0 :=
          mul_nonneg (div_nonneg hbcpos.le hbpos.le) hT0nn
        have h := mul_le_mul_of_nonneg_right hsmall' htarget_nn
        dsimp [εc]
        nlinarith [h]
      have hle_f : 18 * (Q0.C 1) * T0 * εf ≤ (bc / b) * T0 := by
        have hs1 : 36 * (Q0.C 1) * T1 ≤ bc / b := by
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
    nlinarith [hmax_le, hT0nn]
  have htest : ∀ t : ℕ, ∀ r ∈ Set.Icc (0 : ℝ) (signH row N),
      ‖scalePhase (signBPrime row N) (signH row N)
        (testedPath α χ row flow.Φ n s N i j i t r Z -
          independentPath flow.Φ s r (Z i))‖ ≤
        2 * (signB row N / signBPrime row N) * predictionTarget row N 0 := by
    intro t
    induction t with
    | zero =>
      intro r hr
      have hzero : testedPath α χ row flow.Φ n s N i j i 0 r Z =
          independentPath flow.Φ s r (Z i) := rfl
      rw [hzero, sub_self, scalePhase_zero, norm_zero]
      simpa using hεcnn
    | succ t ih =>
      intro r hr
      let γ : Fin N → ℝ → Phase := fun k r' =>
        if k = i then testedPath α χ row flow.Φ n s N i j i t r' Z
        else backgroundPath α χ row flow.Φ n s N i j n k r' Z
      have hγcont : ∀ k : Fin N, ContinuousOn (γ k)
          (Set.Icc (0 : ℝ) (signH row N)) := by
        intro k
        by_cases hk : k = i
        · simp [γ, hk]
          exact continuousOn_testedPath_all flow.characteristic hχ hrow hN hs hT
            n i j i Z t
        · simp [γ, hk]
          exact hbgcont k
      have hγclose : ∀ k : Fin N, ∀ r' ∈ Set.Icc (0 : ℝ) (signH row N),
          ‖scalePhase (signBPrime row N) (signH row N)
            (γ k r' - independentPath flow.Φ s r' (Z k))‖ ≤ εi := by
        intro k r' hr'
        by_cases hk : k = i
        · have hcl := ih r' hr'
          have hle' : εc ≤ εi := le_max_left _ _
          have hγk : γ k r' = testedPath α χ row flow.Φ n s N i j i t r' Z := by
            simp [γ, hk]
          rw [hγk]
          simpa [hk] using hcl.trans hle'
        · have hcl := hbgclose k r' hr'
          have hle' : εf ≤ εi := le_max_right _ _
          have hγk : γ k r' = backgroundPath α χ row flow.Φ n s N i j n k r' Z := by
            simp [γ, hk]
          rw [hγk]
          exact hcl.trans hle'
      have hstep := cut_repeat_update_step_row (flow := flow) (s := s) (C := 1)
        (N := N) (Z := Z) hχ hrow hd hN hs hT zero_le_one hgood 0 Q0 i j j
        γ hγcont (u := r) hr (by simpa [εi] using hεinn) hγclose
        (by simpa [predictionRadii_zero, εi, εc, εf, b, h, bc, T0, T1] using hεmaj_test)
        (hEcontAll i)
      simp only [predictionRadii_zero] at hstep
      have hfun : (fun r' => ((N : ℝ)⁻¹) •
            ∑ p' ∈ predictionOmitIndex i j j,
              predictionQ α χ row N (signB row N)
                (position (γ i r' - γ p' r')) (velocity (γ i r' - γ p' r'))) =
          fun r' => ((N : ℝ)⁻¹) •
            ∑ k ∈ predictionIndexSet i j,
              predictionQ α χ row N (signB row N)
                (position (testedPath α χ row flow.Φ n s N i j i t r' Z -
                  backgroundPath α χ row flow.Φ n s N i j n k r' Z))
                (velocity (testedPath α χ row flow.Φ n s N i j i t r' Z -
                  backgroundPath α χ row flow.Φ n s N i j n k r' Z)) := by
        funext r'
        rw [m7_predictionOmitIndex_i_j_j N i j]
        congr 1
        refine Finset.sum_congr rfl ?_
        intro p' hp'
        have hp'i : p' ≠ i := (mem_predictionIndexSet.mp hp').1
        have hγi : γ i r' = testedPath α χ row flow.Φ n s N i j i t r' Z := by
          simp [γ]
        have hγp : γ p' r' = backgroundPath α χ row flow.Φ n s N i j n p' r' Z := by
          simp [γ, hp'i]
        rw [hγi, hγp]
      rw [hfun] at hstep
      have hsucc := testedPath_succ_eq α χ row flow.Φ n s N i j i t r Z
      rw [hsucc]
      refine hstep.trans ?_
      simpa [T0, bc, b, h, one_mul, predictionRadii_zero] using hclose_step

  exact ⟨htest, fun k r hr => by
    simpa [b, h, εf, T1] using hbgclose k r hr⟩

end RieszChaos.ProofsB.S11Migrate.M7
