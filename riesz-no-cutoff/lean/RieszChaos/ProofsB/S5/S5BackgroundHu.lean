module

public import RieszChaos.ProofsB.S5.S5PositionFactor
public import RieszChaos.ProofsB.S5.S5Background

/-!
# The `h/u` position refinement for the background iterates (S5 part (i))

These are the `h/u`-weighted versions of `backgroundPath_coarse_close` and
`backgroundPath_final_close`.  They are derived from the accepted scaled
estimates by rewriting each non-trivial iterate as an `integralUpdate` and
using the integral position representation
`norm_scalePhaseHu_le_of_integralUpdate_sub`.

The scope is split explicitly between `u = 0`, where the starting positions
(and in fact the full phases) coincide and the position difference is zero,
and `u > 0`, where the factor `h/u` is asserted.  At `u = 0` the weight is
not used (`huPositionWeight h 0 = 0`).
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Real BigOperators ContDiff InnerProductSpace

namespace RieszChaos

/-- The `h/u`-weighted coarse-background estimate: all `t < n` iterates of
`eq:update` agree with the independent paths to `2 (b/b') C N^{-a_0+κ}` in
the `h/u`-weighted norm at every offset `0 < u ≤ h`, and coincide with the
independent paths at offset `u = 0`. -/
theorem backgroundPath_coarse_close_hu
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    (flow : IndependentVlasovFlow α T f)
    {s C : ℝ} {N : ℕ} {Z : Config N}
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    (hd : (row.d : ℝ) < 1) (hN : 1 ≤ N)
    (hs : s ∈ Set.Icc (0 : ℝ) T) (hT : 0 ≤ T)
    (hC : 0 ≤ C) (hgood : PredictionGood C α T f χ flow s N Z)
    (hQ0 : PredictionScaledForceDerivInput α χ row N (signB row N) 1)
    (hEcontAll : ∀ k : Fin N, ContinuousOn
      (fun r : ℝ => rieszField α f (s + r)
        (position (independentPath flow.Φ s r (Z k))))
      (Set.Icc (0 : ℝ) (signH row N)))
    {i j : Fin N} (n : ℕ)
    (hsmall : 36 * (hQ0.C 1) * C * predictionTarget row N 0 ≤ 1)
    (hεmaj : signBPrime row N *
      (2 * (2 * (signB row N / signBPrime row N) * (C * predictionTarget row N 0))) *
        (predictionP row + 1) ≤ signB row N / 2) :
    ∀ t : ℕ, t < n →
      (∀ k : Fin N, backgroundPath α χ row flow.Φ n s N i j t k 0 Z =
        independentPath flow.Φ s 0 (Z k)) ∧
      (∀ k : Fin N, ∀ u ∈ Set.Ioc (0 : ℝ) (signH row N),
        ‖scalePhaseHu (signBPrime row N) (signH row N) u
          (backgroundPath α χ row flow.Φ n s N i j t k u Z -
            independentPath flow.Φ s u (Z k))‖ ≤
          2 * (signB row N / signBPrime row N) * (C * predictionTarget row N 0)) ∧
      (∀ k : Fin N, ContinuousOn
        (fun r : ℝ => backgroundPath α χ row flow.Φ n s N i j t k r Z)
        (Set.Icc (0 : ℝ) (signH row N))) := by
  intro t ht
  obtain ⟨hclose_t, hcont_t⟩ := backgroundPath_coarse_close
    (flow := flow) (s := s) (C := C) (N := N) (Z := Z)
    hχ hrow hd hN hs hT hC hgood hQ0 hEcontAll n hsmall hεmaj t ht
  refine ⟨?_, ?_, hcont_t⟩
  · intro k
    have hs_mem : s ∈ profileTimeInterval T :=
      mem_profileTimeInterval_of_mem_Icc hT hs
    rw [backgroundPath_zero flow.characteristic hs_mem χ row n N i j t k Z]
    simp [independentPath, flow.characteristic.identity s hs_mem (Z k)]
  · intro k u hu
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
      have hdiff : backgroundPath α χ row flow.Φ n s N i j 0 k u Z -
          independentPath flow.Φ s u (Z k) = 0 := by
        simp [backgroundPath]
      have hz : scalePhaseHu (signBPrime row N) (signH row N) u (0 : Phase) = 0 := by
        simp [scalePhaseHu, position, velocity]
      rw [hdiff, hz, norm_zero]
      exact hε0
    · obtain ⟨t', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp htpos)
      by_cases hk : k ∈ predictionIndexSet i j
      · let rhs : ℝ → Pos := fun r => ((N : ℝ)⁻¹) • ∑ p' ∈ predictionOmitIndex k i j,
          predictionQ α χ row N (if t' + 1 = n then signBPrime row N else signB row N)
            (position (backgroundPath α χ row flow.Φ n s N i j t' k r Z -
              backgroundPath α χ row flow.Φ n s N i j t' p' r Z))
            (velocity (backgroundPath α χ row flow.Φ n s N i j t' k r Z -
              backgroundPath α χ row flow.Φ n s N i j t' p' r Z))
        let rhsE : ℝ → Pos := fun r =>
          rieszField α f (s + r) (position (independentPath flow.Φ s r (Z k)))
        have hbg_eq : ∀ r : ℝ,
            backgroundPath α χ row flow.Φ n s N i j (t' + 1) k r Z =
              integralUpdate rhs (Z k) r := by
          intro r
          exact backgroundPath_succ_eq_of_mem (α := α) (n := n) (s := s)
            (Φ := flow.Φ) χ row hk t' r Z
        have hcontU₁ : ContinuousOn (fun r : ℝ => integralUpdate rhs (Z k) r)
            (Set.Icc (0 : ℝ) h) := by
          have heq : (fun r : ℝ => integralUpdate rhs (Z k) r) =
              fun r => backgroundPath α χ row flow.Φ n s N i j (t' + 1) k r Z := by
            funext r
            exact (hbg_eq r).symm
          rw [heq]
          exact hcont_t k
        have hcontU₂ : ContinuousOn (fun r : ℝ => integralUpdate rhsE (Z k) r)
            (Set.Icc (0 : ℝ) h) :=
          continuousOn_integralUpdate rhsE (Z k) hh.le (by simpa [rhsE] using hEcontAll k)
        have hclose : ∀ r ∈ Set.Icc (0 : ℝ) h,
            ‖scalePhase b h (integralUpdate rhs (Z k) r - integralUpdate rhsE (Z k) r)‖ ≤ ε := by
          intro r hr
          have h1 := hclose_t k r hr
          have hind_r : independentPath flow.Φ s r (Z k) =
              integralUpdate rhsE (Z k) r := by
            refine independentPath_eq_integralUpdate flow.characteristic hs hT hr.1
              (le_trans hr.2 hhle) (Z k) ?_
            exact (hEcontAll k).mono (by intro q hq; exact ⟨hq.1, le_trans hq.2 hr.2⟩)
          rw [hbg_eq r, hind_r] at h1
          simpa [b, h, ε] using h1
        have hind_u : independentPath flow.Φ s u (Z k) = integralUpdate rhsE (Z k) u := by
          refine independentPath_eq_integralUpdate flow.characteristic hs hT hu.1.le
            (le_trans hu.2 hhle) (Z k) ?_
          exact (hEcontAll k).mono (by intro q hq; exact ⟨hq.1, le_trans hq.2 hu.2⟩)
        have hmain := norm_scalePhaseHu_le_of_integralUpdate_sub (b := b) (h := h)
          (u := u) (ε := ε) hb hh hu.1 hu.2 rfl hcontU₁ hcontU₂ hclose
        rw [hbg_eq u, hind_u]
        simpa [b, h, ε] using hmain
      · have hbg_eq : ∀ r : ℝ,
            backgroundPath α χ row flow.Φ n s N i j (t' + 1) k r Z =
              independentPath flow.Φ s r (Z k) := by
          intro r
          exact backgroundPath_succ_eq_of_not_mem (α := α) (n := n) (s := s)
            χ row flow.Φ hk t' r Z
        have hdiff : backgroundPath α χ row flow.Φ n s N i j (t' + 1) k u Z -
            independentPath flow.Φ s u (Z k) = 0 := by
          rw [hbg_eq u, sub_self]
        have hz : scalePhaseHu (signBPrime row N) (signH row N) u (0 : Phase) = 0 := by
          simp [scalePhaseHu, position, velocity]
        rw [hdiff, hz, norm_zero]
        exact hε0

/-- The `h/u`-weighted final-background estimate: the last background update
(`l = b'`) agrees with the independent path to `2 C N^{a_1+κ}` in the
`h/u`-weighted norm at every offset `0 < u ≤ h`, and coincides with it at
`u = 0`. -/
theorem backgroundPath_final_close_hu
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
    {i j : Fin N} {n : ℕ} (hn : 1 ≤ n)
    (hsmall : 36 * (hQ0.C 1) * C * predictionTarget row N 0 ≤ 1)
    (hεmaj : signBPrime row N *
      (2 * (2 * (signB row N / signBPrime row N) * (C * predictionTarget row N 0))) *
        (predictionP row + 1) ≤ signB row N / 2)
    (hsmall_fine : 18 * (hQ1.C 1) *
      (2 * (signB row N / signBPrime row N) * (C * predictionTarget row N 0)) ≤ 1)
    (hεmaj_fine : signBPrime row N *
      (2 * (2 * (signB row N / signBPrime row N) * (C * predictionTarget row N 0))) *
        (predictionP row + 1) ≤ signBPrime row N / 2) :
    (∀ k : Fin N, backgroundPath α χ row flow.Φ n s N i j n k 0 Z =
      independentPath flow.Φ s 0 (Z k)) ∧
    (∀ k : Fin N, ∀ u ∈ Set.Ioc (0 : ℝ) (signH row N),
      ‖scalePhaseHu (signBPrime row N) (signH row N) u
        (backgroundPath α χ row flow.Φ n s N i j n k u Z -
          independentPath flow.Φ s u (Z k))‖ ≤
        2 * (C * predictionTarget row N 1)) ∧
    (∀ k : Fin N, ContinuousOn
      (fun r : ℝ => backgroundPath α χ row flow.Φ n s N i j n k r Z)
      (Set.Icc (0 : ℝ) (signH row N))) := by
  obtain ⟨hclose, hcont⟩ := backgroundPath_final_close
    (flow := flow) (s := s) (C := C) (N := N) (Z := Z)
    hχ hrow hd hN hs hT hC hgood hQ0 hQ1 hEcontAll hn hsmall hεmaj hsmall_fine hεmaj_fine
  refine ⟨?_, ?_, hcont⟩
  · intro k
    have hs_mem : s ∈ profileTimeInterval T :=
      mem_profileTimeInterval_of_mem_Icc hT hs
    rw [backgroundPath_zero flow.characteristic hs_mem χ row n N i j n k Z]
    simp [independentPath, flow.characteristic.identity s hs_mem (Z k)]
  · intro k u hu
    let b : ℝ := signBPrime row N
    let h : ℝ := signH row N
    let ε : ℝ := 2 * (C * predictionTarget row N 1)
    have hb : 0 < b := signBPrime_pos' row hN
    have hh : 0 < h := signH_pos'' row hN
    have hhle : h ≤ 1 := signH_le_one'' row hrow hN
    have hε0 : 0 ≤ ε := by
      have ht1 : 0 < predictionTarget row N 1 := predictionTarget_pos row hrow hN 1
      dsimp [ε]
      positivity
    have hsub : n - 1 + 1 = n := Nat.sub_add_cancel hn
    have hstage : ∀ r : ℝ,
        backgroundPath α χ row flow.Φ n s N i j n k r Z =
          backgroundPath α χ row flow.Φ n s N i j (n - 1 + 1) k r Z := by
      intro r
      rw [hsub]
    by_cases hk : k ∈ predictionIndexSet i j
    · let rhs : ℝ → Pos := fun r => ((N : ℝ)⁻¹) • ∑ p' ∈ predictionOmitIndex k i j,
        predictionQ α χ row N (if (n - 1) + 1 = n then signBPrime row N else signB row N)
          (position (backgroundPath α χ row flow.Φ n s N i j (n - 1) k r Z -
            backgroundPath α χ row flow.Φ n s N i j (n - 1) p' r Z))
          (velocity (backgroundPath α χ row flow.Φ n s N i j (n - 1) k r Z -
            backgroundPath α χ row flow.Φ n s N i j (n - 1) p' r Z))
      let rhsE : ℝ → Pos := fun r =>
        rieszField α f (s + r) (position (independentPath flow.Φ s r (Z k)))
      have hbg_eq : ∀ r : ℝ,
          backgroundPath α χ row flow.Φ n s N i j n k r Z = integralUpdate rhs (Z k) r := by
        intro r
        rw [hstage r]
        exact backgroundPath_succ_eq_of_mem (α := α) (n := n) (s := s)
          (Φ := flow.Φ) χ row hk (n - 1) r Z
      have hcontU₁ : ContinuousOn (fun r : ℝ => integralUpdate rhs (Z k) r)
          (Set.Icc (0 : ℝ) h) := by
        have heq : (fun r : ℝ => integralUpdate rhs (Z k) r) =
            fun r => backgroundPath α χ row flow.Φ n s N i j n k r Z := by
          funext r
          exact (hbg_eq r).symm
        rw [heq]
        exact hcont k
      have hcontU₂ : ContinuousOn (fun r : ℝ => integralUpdate rhsE (Z k) r)
          (Set.Icc (0 : ℝ) h) :=
        continuousOn_integralUpdate rhsE (Z k) hh.le (by simpa [rhsE] using hEcontAll k)
      have hclose' : ∀ r ∈ Set.Icc (0 : ℝ) h,
          ‖scalePhase b h (integralUpdate rhs (Z k) r - integralUpdate rhsE (Z k) r)‖ ≤ ε := by
        intro r hr
        have h1 := hclose k r hr
        have hind_r : independentPath flow.Φ s r (Z k) =
            integralUpdate rhsE (Z k) r := by
          refine independentPath_eq_integralUpdate flow.characteristic hs hT hr.1
            (le_trans hr.2 hhle) (Z k) ?_
          exact (hEcontAll k).mono (by intro q hq; exact ⟨hq.1, le_trans hq.2 hr.2⟩)
        rw [hbg_eq r, hind_r] at h1
        simpa [b, h, ε] using h1
      have hind_u : independentPath flow.Φ s u (Z k) = integralUpdate rhsE (Z k) u := by
        refine independentPath_eq_integralUpdate flow.characteristic hs hT hu.1.le
          (le_trans hu.2 hhle) (Z k) ?_
        exact (hEcontAll k).mono (by intro q hq; exact ⟨hq.1, le_trans hq.2 hu.2⟩)
      have hmain := norm_scalePhaseHu_le_of_integralUpdate_sub (b := b) (h := h)
        (u := u) (ε := ε) hb hh hu.1 hu.2 rfl hcontU₁ hcontU₂ hclose'
      rw [hbg_eq u, hind_u]
      simpa [b, h, ε] using hmain
    · have hbg_eq : ∀ r : ℝ,
          backgroundPath α χ row flow.Φ n s N i j n k r Z =
            independentPath flow.Φ s r (Z k) := by
        intro r
        rw [hstage r]
        exact backgroundPath_succ_eq_of_not_mem (α := α) (n := n) (s := s)
          χ row flow.Φ hk (n - 1) r Z
      have hdiff : backgroundPath α χ row flow.Φ n s N i j n k u Z -
          independentPath flow.Φ s u (Z k) = 0 := by
        rw [hbg_eq u, sub_self]
      have hz : scalePhaseHu (signBPrime row N) (signH row N) u (0 : Phase) = 0 := by
        simp [scalePhaseHu, position, velocity]
      rw [hdiff, hz, norm_zero]
      exact hε0

end RieszChaos
