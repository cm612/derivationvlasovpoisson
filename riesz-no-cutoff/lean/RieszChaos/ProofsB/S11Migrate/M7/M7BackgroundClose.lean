module

public import RieszChaos.ProofsB.S11Migrate.M7.M7BackgroundDefs
public import RieszChaos.ProofsB.SignCore.SglPath
public import RieszChaos.ProofsB.Cut.RepRowStep
public import RieszChaos.ProofsB.Cut.RepRowLocalScales
public import RieszChaos.ProofsB.Cut.PathField
public import RieszChaos.ProofsB.S5.FiniteStep.S5FiniteStepBasic

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Real BigOperators ContDiff InnerProductSpace

namespace RieszChaos.ProofsB.S11Migrate.M7

open RieszChaos
open RieszChaos.ProofsB
open RieszChaos.ProofsB.S5Additive

/-- Stationary closeness of all background iterates to the independent
characteristics.  For every iterate `t` (with no `t ≤ n` restriction), every
label and every offset `r ∈ [0,h]`, the `b'`-scaled distance to
`independentPath` is at most the fine bound `2 N^{-a_1+κ}` at `t = n` and at
most the coarse bound `2 (b/b') N^{-a_0+κ}` at every other `t`. -/
theorem m7_backgroundPath_close_all_row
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
    ∀ t : ℕ, ∀ k : Fin N, ∀ r ∈ Set.Icc (0 : ℝ) (signH row N),
      ‖scalePhase (signBPrime row N) (signH row N)
        (backgroundPath α χ row flow.Φ n s N i j t k r Z -
          independentPath flow.Φ s r (Z k))‖ ≤
      if t = n then 2 * predictionTarget row N 1
      else 2 * (signB row N / signBPrime row N) * predictionTarget row N 0 := by
  have hd : (row.d : ℝ) < 1 := by
    rcases hrow with rfl | rfl <;> norm_num [scalesRowSubcritical, scalesRowCoulomb]
  have hT : 0 ≤ T := hf.hT.le
  let M : ℝ := forceOrderOneMajorant α χ hχ row
  let b : ℝ := signB row N
  let bp : ℝ := signBPrime row N
  let H : ℝ := signH row N
  let T0 : ℝ := predictionTarget row N 0
  let T1 : ℝ := predictionTarget row N 1
  let εc : ℝ := 2 * (b / bp) * T0
  let εf : ℝ := 2 * T1
  have hbpos : 0 < b := by simpa [b] using signB_pos' row hN
  have hb'pos : 0 < bp := by simpa [bp] using signBPrime_pos' row hN
  have hhpos : 0 < H := by simpa [H] using signH_pos'' row hN
  have hT0pos : 0 < T0 := by simpa [T0] using predictionTarget_pos row hrow hN 0
  have hT1pos : 0 < T1 := by simpa [T1] using predictionTarget_pos row hrow hN 1
  have hεc0 : 0 ≤ εc := by
    have hr : 0 ≤ b / bp := div_nonneg hbpos.le hb'pos.le
    dsimp [εc]
    positivity
  have hεf0 : 0 ≤ εf := by dsimp [εf]; positivity
  have hsmall : 36 * M * 1 * T0 ≤ 1 := by simpa [M, T0] using hcore.1
  have hεmaj : bp * (2 * (2 * (b / bp) * (1 * T0))) * (predictionP row + 1) ≤
      b / 2 := by simpa [bp, b, T0] using hcore.2.1
  have hsmall_fine : 18 * M * (2 * (b / bp) * (1 * T0)) ≤ 1 := by
    simpa [M, b, bp, T0] using hcore.2.2.1
  have hεmaj_fine : bp * (2 * (2 * (b / bp) * (1 * T0))) * (predictionP row + 1) ≤
      bp / 2 := by simpa [bp, b, T0] using hcore.2.2.2.1
  have hsmall_test1 : 36 * M * (1 * T1) ≤ b / bp := by
    simpa [M, b, bp, T1] using hcore.2.2.2.2.1
  have hεmaj_both : bp * (2 * (b / bp) * (1 * T0) + 2 * (1 * T1)) *
      (predictionP row + 1) ≤ b / 4 := by
    simpa [bp, b, T0, T1] using hcore.2.2.2.2.2.2.2
  have hεc_eq : εc = 2 * (b / bp) * (1 * T0) := by
    dsimp [εc]; ring
  have hεf_eq : εf = 2 * T1 := rfl
  have hEcontAll : ∀ k : Fin N, ContinuousOn
      (fun r : ℝ => rieszField α f (s + r)
        (position (independentPath flow.Φ s r (Z k))))
      (Set.Icc (0 : ℝ) (signH row N)) := by
    intro k
    let F := fun r => (s + r, position (independentPath flow.Φ s r (Z k)))
    have hhle : H ≤ 1 := by simpa [H] using signH_le_one'' row hrow hN
    have hF : ContinuousOn F (Set.Icc (0 : ℝ) H) :=
      (continuous_const.add continuous_id).continuousOn.prodMk
        (continuous_fst.comp_continuousOn
          (continuousOn_independentPath flow.characteristic hs hT hhle (Z k)))
    have hmaps : MapsTo F (Set.Icc (0 : ℝ) H)
        (profileTimeInterval T ×ˢ (univ : Set Pos)) := by
      intro r hr
      exact ⟨⟨add_nonneg hs.1 hr.1, by linarith [hs.2, hr.2, hhle]⟩, mem_univ _⟩
    exact (cut_path_field_continuous hf flow).comp hF hmaps
  let Q0 := orderOneForceDerivInputSignB hα hχ row hrow hd hdα hN
  let Q1 := orderOneForceDerivInputSignBPrime hα hχ row hrow hd hdα hN
  have hCQ := orderOneForceDerivInputs_C_one hα hχ row hrow hd hdα hN
  have hCQ0 : Q0.C 1 = M := by simpa [Q0, M] using hCQ.1
  have hCQ1 : Q1.C 1 = M := by simpa [Q1, M] using hCQ.2
  have hmain : ∀ t : ℕ, ∀ k : Fin N, ∀ r ∈ Set.Icc (0 : ℝ) H,
      ‖scalePhase bp H (backgroundPath α χ row flow.Φ n s N i j t k r Z -
        independentPath flow.Φ s r (Z k))‖ ≤
      if t = n then εf else εc := by
    intro t
    induction t with
    | zero =>
      intro k r hr
      rw [show backgroundPath α χ row flow.Φ n s N i j 0 k r Z =
          independentPath flow.Φ s r (Z k) from rfl]
      rw [sub_self, scalePhase_zero, norm_zero]
      split_ifs
      · exact hεf0
      · exact hεc0
    | succ t ih =>
      intro k r hr
      by_cases hk : k ∈ predictionIndexSet i j
      · by_cases hfine : t + 1 = n
        · -- fine update `j = 1`
          have htne : t ≠ n := by omega
          have hγclose : ∀ k' : Fin N, ∀ r' ∈ Set.Icc (0 : ℝ) H,
              ‖scalePhase bp H (backgroundPath α χ row flow.Φ n s N i j t k' r' Z -
                independentPath flow.Φ s r' (Z k'))‖ ≤ εc := by
            intro k' r' hr'
            have h := ih k' r' hr'
            have h' : (if t = n then εf else εc) = εc := by simp [htne]
            rwa [h'] at h
          have hstep := cut_repeat_update_step_row (flow := flow) (s := s) (C := 1)
            (N := N) (Z := Z) hχ hrow hd hN hs hT zero_le_one hgood 1 Q1 k i j
            (fun k' r' => backgroundPath α χ row flow.Φ n s N i j t k' r' Z)
            (fun k' => continuousOn_backgroundPath_all flow.characteristic hχ hrow hN hs hT
              n i j Z t k')
            (u := r) (by simpa [H] using hr) hεc0 hγclose
            (by
              have hεc' : εc = 2 * (b / bp) * (1 * T0) := hεc_eq
              simpa [hεc', εc, b, bp, T0, predictionRadii_one] using hεmaj_fine)
            (hEcontAll k)
          have hbgrew := backgroundPath_succ_eq_of_mem (α := α) (n := n) (s := s)
            (Φ := flow.Φ) χ row hk t r Z
          rw [ite_eq_left hfine] at hbgrew
          rw [hbgrew]
          have hstep' : ‖scalePhase bp H
              (integralUpdate
                (fun r => ((N : ℝ)⁻¹) • ∑ p' ∈ predictionOmitIndex k i j,
                  predictionQ α χ row N bp
                    (position (backgroundPath α χ row flow.Φ n s N i j t k r Z -
                      backgroundPath α χ row flow.Φ n s N i j t p' r Z))
                    (velocity (backgroundPath α χ row flow.Φ n s N i j t k r Z -
                      backgroundPath α χ row flow.Φ n s N i j t p' r Z)))
                (Z k) r -
                independentPath flow.Φ s r (Z k))‖ ≤
              T1 + 18 * M * T1 * εc := by
            have h := hstep
            simp only [predictionRadii_one, one_mul] at h
            rw [hCQ1] at h
            have hdiv : bp / bp = 1 := div_self hb'pos.ne'
            rw [hdiv, one_mul] at h
            simpa [T1, M] using h
          rw [ite_eq_left hfine]
          refine hstep'.trans ?_
          have hmul : 18 * M * T1 * εc ≤ T1 := by
            have hsf : 18 * M * εc ≤ 1 := by simpa [hεc_eq] using hsmall_fine
            calc 18 * M * T1 * εc
                = (18 * M * εc) * T1 := by ring
              _ ≤ 1 * T1 := mul_le_mul_of_nonneg_right hsf hT1pos.le
              _ = T1 := one_mul _
          dsimp [εf]
          linarith
        · -- coarse update: either from the fine iterate `t = n` or a coarse iterate
          rw [ite_eq_right hfine]
          by_cases htn : t = n
          · -- input is the fine iterate
            have hγclose : ∀ k' : Fin N, ∀ r' ∈ Set.Icc (0 : ℝ) H,
                ‖scalePhase bp H (backgroundPath α χ row flow.Φ n s N i j t k' r' Z -
                  independentPath flow.Φ s r' (Z k'))‖ ≤ εf := by
              intro k' r' hr'
              have h := ih k' r' hr'
              rwa [ite_eq_left htn] at h
            have hεmaj_f : bp * (2 * εf) * (predictionP row + 1) ≤ b / 2 := by
              have hA : 0 ≤ bp * (2 * (b / bp) * (1 * T0)) * (predictionP row + 1) := by
                have hP1 : 0 ≤ predictionP row + 1 := by
                  have := predictionP_pos_s1 hd; linarith
                positivity
              have hsplit : bp * (2 * (b / bp) * (1 * T0) + 2 * (1 * T1)) *
                    (predictionP row + 1) =
                  bp * (2 * (b / bp) * (1 * T0)) * (predictionP row + 1) +
                    bp * (2 * T1) * (predictionP row + 1) := by ring
              have hB : bp * (2 * T1) * (predictionP row + 1) ≤ b / 4 := by
                have h := hεmaj_both
                rw [hsplit] at h
                linarith
              have hgoal : bp * (2 * εf) * (predictionP row + 1) =
                  2 * (bp * (2 * T1) * (predictionP row + 1)) := by
                dsimp [εf]; ring
              rw [hgoal]
              nlinarith
            have hstep := cut_repeat_update_step_row (flow := flow) (s := s) (C := 1)
              (N := N) (Z := Z) hχ hrow hd hN hs hT zero_le_one hgood 0 Q0 k i j
              (fun k' r' => backgroundPath α χ row flow.Φ n s N i j t k' r' Z)
              (fun k' => continuousOn_backgroundPath_all flow.characteristic hχ hrow hN hs hT
                n i j Z t k')
              (u := r) (by simpa [H] using hr) hεf0 hγclose
              (by simpa [b, predictionRadii_zero] using hεmaj_f)
              (hEcontAll k)
            have hbgrew := backgroundPath_succ_eq_of_mem (α := α) (n := n) (s := s)
              (Φ := flow.Φ) χ row hk t r Z
            rw [ite_eq_right hfine] at hbgrew
            rw [hbgrew]
            have hstep' : ‖scalePhase bp H
                (integralUpdate
                  (fun r => ((N : ℝ)⁻¹) • ∑ p' ∈ predictionOmitIndex k i j,
                    predictionQ α χ row N b
                      (position (backgroundPath α χ row flow.Φ n s N i j t k r Z -
                        backgroundPath α χ row flow.Φ n s N i j t p' r Z))
                      (velocity (backgroundPath α χ row flow.Φ n s N i j t k r Z -
                        backgroundPath α χ row flow.Φ n s N i j t p' r Z)))
                  (Z k) r -
                  independentPath flow.Φ s r (Z k))‖ ≤
                (b / bp) * T0 + 18 * M * T0 * εf := by
              have h := hstep
              simp only [predictionRadii_zero, one_mul] at h
              rw [hCQ0] at h
              simpa [M, T0] using h
            refine hstep'.trans ?_
            have hmul : 18 * M * T0 * εf ≤ (b / bp) * T0 := by
              have hst : 36 * M * T1 ≤ b / bp := by simpa using hsmall_test1
              have hε : εf = 2 * T1 := rfl
              rw [hε]
              calc 18 * M * T0 * (2 * T1)
                  = (36 * M * T1) * T0 := by ring
                _ ≤ (b / bp) * T0 :=
                    mul_le_mul_of_nonneg_right hst hT0pos.le
            dsimp [εc]
            linarith
          · -- input is a coarse iterate
            have hγclose : ∀ k' : Fin N, ∀ r' ∈ Set.Icc (0 : ℝ) H,
                ‖scalePhase bp H (backgroundPath α χ row flow.Φ n s N i j t k' r' Z -
                  independentPath flow.Φ s r' (Z k'))‖ ≤ εc := by
              intro k' r' hr'
              have h := ih k' r' hr'
              rwa [ite_eq_right htn] at h
            have hεmaj_c : bp * (2 * εc) * (predictionP row + 1) ≤ b / 2 := by
              have hεc' : εc = 2 * (b / bp) * (1 * T0) := hεc_eq
              simpa [hεc'] using hεmaj
            have hstep := cut_repeat_update_step_row (flow := flow) (s := s) (C := 1)
              (N := N) (Z := Z) hχ hrow hd hN hs hT zero_le_one hgood 0 Q0 k i j
              (fun k' r' => backgroundPath α χ row flow.Φ n s N i j t k' r' Z)
              (fun k' => continuousOn_backgroundPath_all flow.characteristic hχ hrow hN hs hT
                n i j Z t k')
              (u := r) (by simpa [H] using hr) hεc0 hγclose
              (by simpa [b, predictionRadii_zero] using hεmaj_c)
              (hEcontAll k)
            have hbgrew := backgroundPath_succ_eq_of_mem (α := α) (n := n) (s := s)
              (Φ := flow.Φ) χ row hk t r Z
            rw [ite_eq_right hfine] at hbgrew
            rw [hbgrew]
            have hstep' : ‖scalePhase bp H
                (integralUpdate
                  (fun r => ((N : ℝ)⁻¹) • ∑ p' ∈ predictionOmitIndex k i j,
                    predictionQ α χ row N b
                      (position (backgroundPath α χ row flow.Φ n s N i j t k r Z -
                        backgroundPath α χ row flow.Φ n s N i j t p' r Z))
                      (velocity (backgroundPath α χ row flow.Φ n s N i j t k r Z -
                        backgroundPath α χ row flow.Φ n s N i j t p' r Z)))
                  (Z k) r -
                  independentPath flow.Φ s r (Z k))‖ ≤
                (b / bp) * T0 + 18 * M * T0 * εc := by
              have h := hstep
              simp only [predictionRadii_zero, one_mul] at h
              rw [hCQ0] at h
              simpa [M, T0] using h
            refine hstep'.trans ?_
            have hmul : 18 * M * T0 * εc ≤ (b / bp) * T0 := by
              have hsm : 36 * M * 1 * T0 ≤ 1 := hsmall
              have hrew : 36 * M * 1 * T0 = 36 * M * T0 := by ring
              rw [hrew] at hsm
              have hbase : 0 ≤ (b / bp) * T0 :=
                mul_nonneg (div_nonneg hbpos.le hb'pos.le) hT0pos.le
              calc 18 * M * T0 * εc
                  = 18 * M * T0 * (2 * (b / bp) * (1 * T0)) := by rw [hεc_eq]
                _ = (36 * M * 1 * T0) * ((b / bp) * T0) := by ring
                _ ≤ 1 * ((b / bp) * T0) := mul_le_mul_of_nonneg_right hsmall hbase
                _ = (b / bp) * T0 := one_mul _
            dsimp [εc]
            linarith
      · -- label not in the prediction index set: no update
        rw [backgroundPath_succ_eq_of_not_mem (α := α) (n := n) (s := s) χ row flow.Φ hk t r Z]
        rw [sub_self, scalePhase_zero, norm_zero]
        split_ifs
        · exact hεf0
        · exact hεc0
  intro t k r hr
  have h := hmain t k r (by simpa [H] using hr)
  simpa [H, T0, T1, b, bp, εc, εf] using h

end RieszChaos.ProofsB.S11Migrate.M7
