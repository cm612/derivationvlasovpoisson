module

public import RieszChaos.ProofsB.S5.S5PositionFactor
public import RieszChaos.ProofsB.S5.S5Induction

/-!
# The `h/u` position refinement for the tested paths (S5 part (i))

The `h/u`-weighted version of `testedPath_close`.  At `t = 0` the tested
path is the independent path itself, so the difference vanishes and the
factor is not needed; for `t ≥ 1` the iterate is an `integralUpdate` and the
integral position representation gives the factor `h/u` at every positive
offset `u ≤ h`.  Offset `u = 0` is recorded separately: both paths start at
`Z start`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Real BigOperators ContDiff InnerProductSpace

namespace RieszChaos

/-- The `h/u`-weighted tested-path estimate: all `t ≤ n` tested iterates
agree with the independent path to `2 (b/b') C N^{-a_0+κ}` in the
`h/u`-weighted norm at every offset `0 < u ≤ h`, and coincide with it at
`u = 0`. -/
theorem testedPath_close_hu
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    (flow : IndependentVlasovFlow α T f)
    {s C : ℝ} {N : ℕ} {Z : Config N}
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    (hd : (row.d : ℝ) < 1) (hN : 1 ≤ N)
    (hs : s ∈ Set.Icc (0 : ℝ) T) (hT : 0 ≤ T)
    (hC : 0 ≤ C) (hgood : PredictionGood C α T f χ flow s N Z)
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
    ∀ t : ℕ, t ≤ n →
      (testedPath α χ row flow.Φ n s N i j start t 0 Z =
        independentPath flow.Φ s 0 (Z start)) ∧
      (∀ u ∈ Set.Ioc (0 : ℝ) (signH row N),
        ‖scalePhaseHu (signBPrime row N) (signH row N) u
          (testedPath α χ row flow.Φ n s N i j start t u Z -
            independentPath flow.Φ s u (Z start))‖ ≤
          2 * (signB row N / signBPrime row N) * (C * predictionTarget row N 0)) ∧
      ContinuousOn (fun r : ℝ => testedPath α χ row flow.Φ n s N i j start t r Z)
        (Set.Icc (0 : ℝ) (signH row N)) := by
  intro t ht
  obtain ⟨hclose_t, hcont_t⟩ := testedPath_close (flow := flow) (s := s)
    (C := C) (N := N) (Z := Z) hχ hrow hd hN hs hT hC hgood hQ0 hQ1 hEcontAll
    hstart hother hne hn hsmall hεmaj hsmall_fine hεmaj_fine hsmall_test1 hεmaj_test t ht
  refine ⟨?_, ?_, hcont_t⟩
  · have hs_mem : s ∈ profileTimeInterval T :=
      mem_profileTimeInterval_of_mem_Icc hT hs
    rw [testedPath_zero flow.characteristic hs_mem χ row n N i j start t Z]
    simp [independentPath, flow.characteristic.identity s hs_mem (Z start)]
  · intro u hu
    let b : ℝ := signBPrime row N
    let h : ℝ := signH row N
    let ε : ℝ := 2 * (signB row N / signBPrime row N) * (C * predictionTarget row N 0)
    have hb : 0 < b := signBPrime_pos' row hN
    have hh : 0 < h := signH_pos'' row hN
    have hhle : h ≤ 1 := signH_le_one'' row hrow hN
    have hε0 : 0 ≤ ε := by
      have hb0 : 0 < signB row N := signB_pos' row hN
      have hbp : 0 < signBPrime row N := signBPrime_pos' row hN
      have ht0 : 0 < predictionTarget row N 0 := predictionTarget_pos row hrow hN 0
      dsimp [ε]
      positivity
    rcases Nat.eq_zero_or_pos t with ht0 | htpos
    · subst ht0
      have hdiff : testedPath α χ row flow.Φ n s N i j start 0 u Z -
          independentPath flow.Φ s u (Z start) = 0 := by
        simp [testedPath]
      have hz : scalePhaseHu (signBPrime row N) (signH row N) u (0 : Phase) = 0 := by
        simp [scalePhaseHu, position, velocity]
      rw [hdiff, hz, norm_zero]
      exact hε0
    · obtain ⟨t', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp htpos)
      let rhs : ℝ → Pos := fun r => ((N : ℝ)⁻¹) • ∑ k ∈ predictionIndexSet i j,
        predictionQ α χ row N (signB row N)
          (position (testedPath α χ row flow.Φ n s N i j start t' r Z -
            backgroundPath α χ row flow.Φ n s N i j n k r Z))
          (velocity (testedPath α χ row flow.Φ n s N i j start t' r Z -
            backgroundPath α χ row flow.Φ n s N i j n k r Z))
      let rhsE : ℝ → Pos := fun r =>
        rieszField α f (s + r) (position (independentPath flow.Φ s r (Z start)))
      have htest_eq : ∀ r : ℝ,
          testedPath α χ row flow.Φ n s N i j start (t' + 1) r Z =
            integralUpdate rhs (Z start) r := by
        intro r
        exact testedPath_succ_eq α χ row flow.Φ n s N i j start t' r Z
      have hcontU₁ : ContinuousOn (fun r : ℝ => integralUpdate rhs (Z start) r)
          (Set.Icc (0 : ℝ) h) := by
        have heq : (fun r : ℝ => integralUpdate rhs (Z start) r) =
            fun r => testedPath α χ row flow.Φ n s N i j start (t' + 1) r Z := by
          funext r
          exact (htest_eq r).symm
        rw [heq]
        exact hcont_t
      have hcontU₂ : ContinuousOn (fun r : ℝ => integralUpdate rhsE (Z start) r)
          (Set.Icc (0 : ℝ) h) :=
        continuousOn_integralUpdate rhsE (Z start) hh.le (by simpa [rhsE] using hEcontAll start)
      have hclose : ∀ r ∈ Set.Icc (0 : ℝ) h,
          ‖scalePhase b h (integralUpdate rhs (Z start) r - integralUpdate rhsE (Z start) r)‖ ≤ ε := by
        intro r hr
        have h1 := hclose_t r hr
        have hind_r : independentPath flow.Φ s r (Z start) =
            integralUpdate rhsE (Z start) r := by
          refine independentPath_eq_integralUpdate flow.characteristic hs hT hr.1
            (le_trans hr.2 hhle) (Z start) ?_
          exact (hEcontAll start).mono (by intro q hq; exact ⟨hq.1, le_trans hq.2 hr.2⟩)
        rw [htest_eq r, hind_r] at h1
        simpa [b, h, ε] using h1
      have hind_u : independentPath flow.Φ s u (Z start) = integralUpdate rhsE (Z start) u := by
        refine independentPath_eq_integralUpdate flow.characteristic hs hT hu.1.le
          (le_trans hu.2 hhle) (Z start) ?_
        exact (hEcontAll start).mono (by intro q hq; exact ⟨hq.1, le_trans hq.2 hu.2⟩)
      have hmain := norm_scalePhaseHu_le_of_integralUpdate_sub (b := b) (h := h)
        (u := u) (ε := ε) hb hh hu.1 hu.2 rfl hcontU₁ hcontU₂ hclose
      rw [htest_eq u, hind_u]
      simpa [b, h, ε] using hmain

end RieszChaos
