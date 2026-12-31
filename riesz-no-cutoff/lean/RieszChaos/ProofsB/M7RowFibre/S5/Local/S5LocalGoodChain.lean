module

public import RieszChaos.ProofsB.M7RowFibre.S5.Local.S5LocalFiniteStep
public import RieszChaos.ProofsB.M7RowFibre.S5.S5Background
public import RieszChaos.ProofsB.M7RowFibre.S5.S5Induction
public import RieszChaos.ProofsB.S3.GoodRowDefs
public import RieszChaos.ProofsB.S5.Local.S5LocalFiniteStep
public import RieszChaos.ProofsB.S5.Local.S5LocalGoodChain
@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Real BigOperators ContDiff InnerProductSpace


namespace RieszChaos

theorem m7rf_testedFamily_closeness_of_good
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    (flow : IndependentVlasovFlow α T f)
    {s C : ℝ} {N : ℕ} {Z : Config N}
    (hα : IsRieszExponent α) (hχ : SmoothCutoff χ) (hf : StrongProfile α T f)
    (hrow : IsSignScaleRow row) (hd : (row.d : ℝ) < 1) (hN : 1 ≤ N)
    (hs : s ∈ Set.Icc (0 : ℝ) T) (hT : 0 ≤ T)
    (hC : 0 ≤ C) (hgood : PredictionGoodRow C α T f χ row flow s N Z)
    (hQ0 : PredictionScaledForceDerivInput α χ row N (signB row N) 1)
    (hQ1 : PredictionScaledForceDerivInput α χ row N (signBPrime row N) 1)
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
    (∀ t : ℕ, t ≤ n → ∀ q ∈ Set.Icc (0 : ℝ) (signH row N),
      ‖scaledPath (signBPrime row N) (signH row N)
          (testedFamily α χ row flow.Φ n s N i j start Z t) q
          (scalePhase (signBPrime row N) (signH row N) (Z start)) -
        scaledPath (signBPrime row N) (signH row N)
          (fun r z => independentPath flow.Φ s r z) q
          (scalePhase (signBPrime row N) (signH row N) (Z start))‖ ≤
        2 * (signB row N / signBPrime row N) * (C * predictionTarget row N 0)) ∧
    (∀ k : Fin N, ∀ q ∈ Set.Icc (0 : ℝ) (signH row N),
      ‖scalePhase (signBPrime row N) (signH row N)
          (backgroundPath α χ row flow.Φ n s N i j n k q Z) -
        scaledPath (signBPrime row N) (signH row N)
          (fun r z => independentPath flow.Φ s r z) q
          (scalePhase (signBPrime row N) (signH row N) (Z k))‖ ≤
        2 * (C * predictionTarget row N 1)) := by
  let b : ℝ := signBPrime row N
  let hsH : ℝ := signH row N
  have hbpos : 0 < b := signBPrime_pos' row hN
  have hhpos : 0 < hsH := signH_pos'' row hN
  have hhle : hsH ≤ 1 := signH_le_one'' row hrow hN
  have hEcontAll : ∀ k : Fin N, ContinuousOn
      (fun r : ℝ => rieszField α f (s + r)
        (position (independentPath flow.Φ s r (Z k))))
      (Set.Icc (0 : ℝ) (signH row N)) := by
    intro k
    exact continuousOn_rieszField_independent hα hf flow.characteristic hs hT hhle (Z k)
  have hclose := m7rf_testedPath_close (flow := flow) (s := s) (C := C) (N := N) (Z := Z)
    hχ hrow hd hN hs hT hC hgood hQ0 hQ1 hEcontAll hstart hother hne hn
    hsmall hεmaj hsmall_fine hεmaj_fine hsmall_test1 hεmaj_test
  have hbg := m7rf_backgroundPath_final_close (flow := flow) (s := s) (C := C) (N := N)
    (i := i) (j := j) (Z := Z)
    hχ hrow hd hN hs hT hC hgood hQ0 hQ1 hEcontAll hn hsmall hεmaj hsmall_fine hεmaj_fine
  constructor
  · intro t ht q hq
    have hcli := (hclose t ht).1 q hq
    have hrewrite : scaledPath b hsH
          (testedFamily α χ row flow.Φ n s N i j start Z t) q
          (scalePhase b hsH (Z start)) -
        scaledPath b hsH (fun r z => independentPath flow.Φ s r z) q
          (scalePhase b hsH (Z start)) =
        scalePhase b hsH
          (testedFamily α χ row flow.Φ n s N i j start Z t q
              (unscalePhase b hsH (scalePhase b hsH (Z start))) -
            independentPath flow.Φ s q
              (unscalePhase b hsH (scalePhase b hsH (Z start)))) := by
      simp only [scaledPath, testedFamily, scalePhase_sub]
    rw [hrewrite]
    have hcli' : ‖scalePhase b hsH
        (testedFamily α χ row flow.Φ n s N i j start Z t q (Z start) -
          independentPath flow.Φ s q (Z start))‖ ≤
        2 * (signB row N / b) * (C * predictionTarget row N 0) := by
      simpa [testedFamily, b, hsH] using hcli
    simpa [b, hsH, unscalePhase_scalePhase hbpos.ne' hhpos.ne'] using hcli'
  · intro k q hq
    have hcli := hbg.1 k q hq
    have hrewrite : scalePhase b hsH
          (backgroundPath α χ row flow.Φ n s N i j n k q Z) -
        scaledPath b hsH (fun r z => independentPath flow.Φ s r z) q
          (scalePhase b hsH (Z k)) =
        scalePhase b hsH
          (backgroundPath α χ row flow.Φ n s N i j n k q Z -
            independentPath flow.Φ s q
              (unscalePhase b hsH (scalePhase b hsH (Z k)))) := by
      simp only [scaledPath]
      rw [scalePhase_sub, unscalePhase_scalePhase hbpos.ne' hhpos.ne']
    rw [hrewrite]
    simpa [b, hsH, unscalePhase_scalePhase hbpos.ne' hhpos.ne'] using hcli


theorem m7rf_testedFamily_local_deriv_bounds_of_good
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    (flow : IndependentVlasovFlow α T f)
    {s C : ℝ} {N : ℕ} {Z : Config N}
    (hα : IsRieszExponent α) (hχ : SmoothCutoff χ) (hf : StrongProfile α T f)
    (hrow : IsSignScaleRow row) (hd : (row.d : ℝ) < 1)
    (hdα : (row.d : ℝ) ≤ 2 - α) (hN : 1 ≤ N)
    (hs : s ∈ Set.Icc (0 : ℝ) T) (hT : 0 ≤ T)
    (hC : 0 ≤ C) (hgood : PredictionGoodRow C α T f χ row flow s N Z)
    (n : ℕ) (i j start other : Fin N)
    (hstart : start = i ∨ start = j) (hother : other = i ∨ other = j)
    (hne : start ≠ other) (hn : 1 ≤ n)
    (hQ0 : PredictionScaledForceDerivInput α χ row N (signB row N) 1)
    (hQ1 : PredictionScaledForceDerivInput α χ row N (signBPrime row N) 1)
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
        (predictionP row + 1) ≤ signB row N / 2)
    (hsmallK : 9 * (hQ0.C 1) * ((C + 1) * predictionTarget row N 0) < 1)
    (hεsmall : signBPrime row N *
      (2 * (signB row N / signBPrime row N) * (C * predictionTarget row N 0) +
        2 * (C * predictionTarget row N 1)) * (predictionP row + 1) ≤
      signB row N / 4) :
    ∃ ρ : ℝ, 0 < ρ ∧
      (∀ z ∈ Metric.ball (scalePhase (signBPrime row N) (signH row N) (Z start)) ρ,
        (∑ k ∈ predictionIndexSet i j,
          predictionHAt row N (signB row N) flow.Φ s
            (unscalePhase (signBPrime row N) (signH row N) z)
            (unscalePhase (signBPrime row N) (signH row N)
              (scalePhase (signBPrime row N) (signH row N) (Z k)))) ≤
          (C + 1) * predictionTarget row N 0) ∧
      (∀ t : ℕ, t ≤ n → ∀ q ∈ Set.Icc (0 : ℝ) (signH row N),
        ∀ z ∈ Metric.ball (scalePhase (signBPrime row N) (signH row N) (Z start)) ρ,
          ‖fderiv ℝ (scaledPath (signBPrime row N) (signH row N)
            (testedFamily α χ row flow.Φ n s N i j start Z t) q) z‖ ≤
            max (independentScaledDerivBound (α := α) (T := T) (f := f)
              (Φ := flow.Φ) hf.toBaseProfile flow.characteristic hs hT
              (h := signH row N) (b := signBPrime row N)
              (signBPrime_pos' row hN) (signH_pos'' row hN)
              (signH_le_one'' row hrow hN)
              (le_trans (signBPrime_le_signB_le_signH row hrow hN).1
                (signBPrime_le_signB_le_signH row hrow hN).2))
            (2 / (1 - 9 * (hQ0.C 1) * ((C + 1) * predictionTarget row N 0)))) := by
  obtain ⟨hclose0, hBclose⟩ := m7rf_testedFamily_closeness_of_good (flow := flow)
    (s := s) (C := C) (N := N) (Z := Z) hα hχ hf hrow hd hN hs hT hC hgood
    hQ0 hQ1 hstart hother hne hn hsmall hεmaj hsmall_fine hεmaj_fine
    hsmall_test1 hεmaj_test
  have hε₀0 : 0 ≤ 2 * (signB row N / signBPrime row N) *
      (C * predictionTarget row N 0) := by
    have htp : 0 < predictionTarget row N 0 := predictionTarget_pos row hrow hN 0
    have hbc : 0 < signB row N := signB_pos' row hN
    have hbp : 0 < signBPrime row N := signBPrime_pos' row hN
    positivity
  exact m7rf_testedFamily_local_deriv_bounds (flow := flow) (s := s) (C := C) (N := N)
    (Z := Z) hα hχ hf hrow hd hdα hN hs hT hC hgood n i j start other
    hstart hother hne hQ0 hε₀0 hclose0 hBclose hsmallK
    hεsmall

end RieszChaos
