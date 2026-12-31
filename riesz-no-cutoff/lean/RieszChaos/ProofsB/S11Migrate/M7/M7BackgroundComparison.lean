module

public import RieszChaos.ProofsB.S11Migrate.M7.M7BackgroundDefs
public import RieszChaos.ProofsB.S11Migrate.M7.M7TestedComparison
public import RieszChaos.ProofsB.Cut.RepRowLocalScales
public import RieszChaos.ProofsB.S5.Local.S5LocalSmallness
public import RieszChaos.ProofsB.S11Migrate.M7.M7BackgroundClose
public import RieszChaos.ProofsB.S11Migrate.M7.M7CompareLval

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Real BigOperators ContDiff InnerProductSpace

namespace RieszChaos.ProofsB.S11Migrate.M7

open RieszChaos
open RieszChaos.ProofsB
open RieszChaos.ProofsB.S5Additive

/-- If `f N → 0` and `δ > 0`, then eventually `4 * f N ≤ δ`. -/
private lemma m1_eventually_four_mul_le
    {f : ℕ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hf : Tendsto f atTop (𝓝 0)) :
    ∀ᶠ N : ℕ in atTop, 4 * f N ≤ δ := by
  have h := eventually_const_mul_le_one (a := 4 / δ) (f := f) hf
  filter_upwards [h] with N hN
  have hmul := mul_le_mul_of_nonneg_right hN hδ.le
  have heq : (4 / δ) * f N * δ = 4 * f N := by
    field_simp [hδ.ne']
  calc 4 * f N = (4 / δ) * f N * δ := heq.symm
    _ ≤ 1 * δ := hmul
    _ = δ := one_mul δ

/-- **Eventual uniform background comparison theorem.** On the one-row good
event `PredictionGoodRow 1`, for all large `N` and uniformly in `s ∈ [0,T]`,
the perturbed-path comparison predicate `M7BackgroundStepComparison` holds
for every iterate `t` (including the final fine step and all later coarse
steps) and every pair of indices, also on the diagonal `i = j`.  Only the
generating profile/flow (`SgcPath`) enters; no law `F`, score, or positivity
is assumed. -/
theorem m7BackgroundStepComparison_eventually
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    (flow : IndependentVlasovFlow α T f) {n : ℕ}
    (hα : IsRieszExponent α) (hf : SgcPath α T f) (hχ : SmoothCutoff χ)
    (hrow : IsSignScaleRow row) (hdα : (row.d : ℝ) ≤ 2 - α) :
    ∀ᶠ N : ℕ in atTop,
      ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ (i j : Fin N) (Z : Config N),
        PredictionGoodRow 1 α T f χ row flow s N Z →
          M7BackgroundStepComparison α T f χ row flow n s N i j Z := by
  have hd : (row.d : ℝ) < 1 := by
    rcases hrow with rfl | rfl <;> norm_num [scalesRowSubcritical, scalesRowCoulomb]
  let δ : ℝ := 1 / (4 * (predictionP row + 1))
  have hPpos : 0 < predictionP row := predictionP_pos_s1 hd
  have hδpos : 0 < δ := by dsimp [δ]; positivity
  have hfT0 : Tendsto (fun N : ℕ => predictionTarget row N 0) atTop (𝓝 0) :=
    tendsto_predictionTarget_zero_zero row hrow
  have hfT1 : Tendsto (fun N : ℕ =>
      (signBPrime row N / signB row N) * predictionTarget row N 1) atTop (𝓝 0) := by
    simpa only [mul_comm] using predictionTarget_one_mul_invRatio_tendsto_zero row hrow
  have hfT0r : Tendsto (fun N : ℕ =>
      (signB row N / signBPrime row N) * predictionTarget row N 0) atTop (𝓝 0) := by
    simpa only [mul_comm] using predictionTarget_zero_mul_ratio_tendsto_zero row hrow
  have hbundle := cut_repeat_eventually_local_smallness_bundle row hrow
    (M := forceOrderOneMajorant α χ hχ row) (C := 1) zero_le_one
  filter_upwards [hbundle, eventually_ge_atTop (1 : ℕ),
    m1_eventually_four_mul_le hδpos hfT0,
    m1_eventually_four_mul_le hδpos hfT1,
    m1_eventually_four_mul_le hδpos hfT0r] with N hcore hN hb0 hb1 hb2
  intro s hs i j Z hgood
  let b : ℝ := signB row N
  let bp : ℝ := signBPrime row N
  let H : ℝ := signH row N
  let T0 : ℝ := predictionTarget row N 0
  let T1 : ℝ := predictionTarget row N 1
  have hbpos : 0 < b := by simpa [b] using signB_pos' row hN
  have hb'pos : 0 < bp := by simpa [bp] using signBPrime_pos' row hN
  have hstat := m7_backgroundPath_close_all_row (flow := flow) (n := n)
    hα hf hχ hrow hdα hN hs i j Z hgood hcore
  intro t k p' hk hp'
  have hkI : k ∈ predictionIndexSet i j := hk
  have hp'I : p' ∈ predictionIndexSet i j := Finset.mem_of_mem_erase hp'
  have hp'ne : p' ≠ k := (Finset.mem_erase.mp hp').1
  let lval : ℝ := m7BackgroundStepLval row n t N
  have hlval : lval = b ∨ lval = bp := by
    dsimp [lval, m7BackgroundStepLval, b, bp]
    split_ifs <;> simp
  have hlpos : 0 < lval := by
    rcases hlval with h | h <;> rw [h]
    · exact hbpos
    · exact hb'pos
  have hlh : lval ≤ H := by
    rcases hlval with h | h <;> rw [h]
    · simpa [b, H] using (signBPrime_le_signB_le_signH row hrow hN).2
    · simpa [bp, H] using le_trans (signBPrime_le_signB_le_signH row hrow hN).1
        (signBPrime_le_signB_le_signH row hrow hN).2
  have hclose : ∀ r ∈ Set.Icc (0 : ℝ) H,
      ‖scalePhase lval H
        ((backgroundPath α χ row flow.Φ n s N i j t k r Z -
            backgroundPath α χ row flow.Φ n s N i j t p' r Z) -
          (independentPath flow.Φ s r (Z k) - independentPath flow.Φ s r (Z p')))‖ ≤ δ := by
    intro r hr
    have hrH : r ∈ Set.Icc (0 : ℝ) (signH row N) := by simpa [H] using hr
    have hk_bp := hstat t k r hrH
    have hp_bp := hstat t p' r hrH
    have hsplit : scalePhase lval H
        ((backgroundPath α χ row flow.Φ n s N i j t k r Z -
            backgroundPath α χ row flow.Φ n s N i j t p' r Z) -
          (independentPath flow.Φ s r (Z k) - independentPath flow.Φ s r (Z p'))) =
        scalePhase lval H (backgroundPath α χ row flow.Φ n s N i j t k r Z -
            independentPath flow.Φ s r (Z k)) -
          scalePhase lval H (backgroundPath α χ row flow.Φ n s N i j t p' r Z -
            independentPath flow.Φ s r (Z p')) := by
      have hEq : (backgroundPath α χ row flow.Φ n s N i j t k r Z -
            backgroundPath α χ row flow.Φ n s N i j t p' r Z) -
          (independentPath flow.Φ s r (Z k) - independentPath flow.Φ s r (Z p')) =
          (backgroundPath α χ row flow.Φ n s N i j t k r Z -
            independentPath flow.Φ s r (Z k)) -
          (backgroundPath α χ row flow.Φ n s N i j t p' r Z -
            independentPath flow.Φ s r (Z p')) := by abel
      rw [hEq, scalePhase_sub]
    rw [hsplit]
    have htri := norm_sub_le
      (scalePhase lval H (backgroundPath α χ row flow.Φ n s N i j t k r Z -
          independentPath flow.Φ s r (Z k)))
      (scalePhase lval H (backgroundPath α χ row flow.Φ n s N i j t p' r Z -
          independentPath flow.Φ s r (Z p')))
    by_cases hfine : t + 1 = n
    · -- `lval = b'`, and `t ≠ n`
      have htne : t ≠ n := by omega
      have hlval' : lval = bp := by
        dsimp [lval, m7BackgroundStepLval, bp]
        simp [hfine]
      have hk_b := hk_bp
      have hp_b := hp_bp
      rw [ite_eq_right htne] at hk_b hp_b
      rw [hlval']
      rw [hlval'] at htri
      refine htri.trans ?_
      have hsum := add_le_add hk_b hp_b
      have hsum_eq : 2 * (signB row N / signBPrime row N) * T0 +
          2 * (signB row N / signBPrime row N) * T0 =
          4 * ((signB row N / signBPrime row N) * T0) := by ring
      calc ‖scalePhase bp H (backgroundPath α χ row flow.Φ n s N i j t k r Z -
              independentPath flow.Φ s r (Z k))‖ +
            ‖scalePhase bp H (backgroundPath α χ row flow.Φ n s N i j t p' r Z -
              independentPath flow.Φ s r (Z p'))‖
          ≤ 2 * (signB row N / signBPrime row N) * T0 +
              2 * (signB row N / signBPrime row N) * T0 := hsum
        _ = 4 * ((signB row N / signBPrime row N) * T0) := hsum_eq
        _ ≤ δ := hb2
    · -- `lval = b`
      have hlval' : lval = b := by
        dsimp [lval, m7BackgroundStepLval, b]
        simp [hfine]
      rw [hlval']
      rw [hlval'] at htri
      refine htri.trans ?_
      by_cases htn : t = n
      · -- fine iterate `t = n`
        have hk_bp' : ‖scalePhase bp H (backgroundPath α χ row flow.Φ n s N i j t k r Z -
              independentPath flow.Φ s r (Z k))‖ ≤ 2 * T1 := by
          have := hk_bp
          rw [ite_eq_left htn] at this
          simpa [T1] using this
        have hp_bp' : ‖scalePhase bp H (backgroundPath α χ row flow.Φ n s N i j t p' r Z -
              independentPath flow.Φ s r (Z p'))‖ ≤ 2 * T1 := by
          have := hp_bp
          rw [ite_eq_left htn] at this
          simpa [T1] using this
        have hconv : ∀ z : Phase,
            ‖scalePhase b H z‖ = (bp / b) * ‖scalePhase bp H z‖ := by
          intro z
          simpa [b, bp, H] using m7_scalePhase_coarse_norm_eq row hN z
        have hk_b : ‖scalePhase b H (backgroundPath α χ row flow.Φ n s N i j t k r Z -
              independentPath flow.Φ s r (Z k))‖ ≤ (bp / b) * (2 * T1) := by
          rw [hconv]
          exact mul_le_mul_of_nonneg_left hk_bp' (div_nonneg hb'pos.le hbpos.le)
        have hp_b : ‖scalePhase b H (backgroundPath α χ row flow.Φ n s N i j t p' r Z -
              independentPath flow.Φ s r (Z p'))‖ ≤ (bp / b) * (2 * T1) := by
          rw [hconv]
          exact mul_le_mul_of_nonneg_left hp_bp' (div_nonneg hb'pos.le hbpos.le)
        have hsum := add_le_add hk_b hp_b
        have hsum_eq : (bp / b) * (2 * T1) + (bp / b) * (2 * T1) =
            4 * ((bp / b) * T1) := by ring
        calc ‖scalePhase b H (backgroundPath α χ row flow.Φ n s N i j t k r Z -
                independentPath flow.Φ s r (Z k))‖ +
              ‖scalePhase b H (backgroundPath α χ row flow.Φ n s N i j t p' r Z -
                independentPath flow.Φ s r (Z p'))‖
            ≤ (bp / b) * (2 * T1) + (bp / b) * (2 * T1) := hsum
          _ = 4 * ((bp / b) * T1) := hsum_eq
          _ ≤ δ := hb1
      · -- coarse iterate `t ≠ n`
        have hk_bp' : ‖scalePhase bp H (backgroundPath α χ row flow.Φ n s N i j t k r Z -
              independentPath flow.Φ s r (Z k))‖ ≤
              2 * (signB row N / signBPrime row N) * T0 := by
          have := hk_bp
          rw [ite_eq_right htn] at this
          simpa using this
        have hp_bp' : ‖scalePhase bp H (backgroundPath α χ row flow.Φ n s N i j t p' r Z -
              independentPath flow.Φ s r (Z p'))‖ ≤
              2 * (signB row N / signBPrime row N) * T0 := by
          have := hp_bp
          rw [ite_eq_right htn] at this
          simpa using this
        have hconv : ∀ z : Phase,
            ‖scalePhase b H z‖ = (bp / b) * ‖scalePhase bp H z‖ := by
          intro z
          simpa [b, bp, H] using m7_scalePhase_coarse_norm_eq row hN z
        have hk_b : ‖scalePhase b H (backgroundPath α χ row flow.Φ n s N i j t k r Z -
              independentPath flow.Φ s r (Z k))‖ ≤ 2 * T0 := by
          rw [hconv]
          calc (bp / b) * ‖scalePhase bp H (backgroundPath α χ row flow.Φ n s N i j t k r Z -
                independentPath flow.Φ s r (Z k))‖
              ≤ (bp / b) * (2 * (signB row N / signBPrime row N) * T0) :=
                mul_le_mul_of_nonneg_left hk_bp' (div_nonneg hb'pos.le hbpos.le)
            _ = 2 * T0 := by
                field_simp [b, bp, hbpos.ne', hb'pos.ne']
                dsimp [b, bp]
                ring
        have hp_b : ‖scalePhase b H (backgroundPath α χ row flow.Φ n s N i j t p' r Z -
              independentPath flow.Φ s r (Z p'))‖ ≤ 2 * T0 := by
          rw [hconv]
          calc (bp / b) * ‖scalePhase bp H (backgroundPath α χ row flow.Φ n s N i j t p' r Z -
                independentPath flow.Φ s r (Z p'))‖
              ≤ (bp / b) * (2 * (signB row N / signBPrime row N) * T0) :=
                mul_le_mul_of_nonneg_left hp_bp' (div_nonneg hb'pos.le hbpos.le)
            _ = 2 * T0 := by
                field_simp [b, bp, hbpos.ne', hb'pos.ne']
                dsimp [b, bp]
                ring
        have hsum := add_le_add hk_b hp_b
        calc ‖scalePhase b H (backgroundPath α χ row flow.Φ n s N i j t k r Z -
                independentPath flow.Φ s r (Z k))‖ +
              ‖scalePhase b H (backgroundPath α χ row flow.Φ n s N i j t p' r Z -
                independentPath flow.Φ s r (Z p'))‖
            ≤ 2 * T0 + 2 * T0 := hsum
          _ = 4 * predictionTarget row N 0 := by dsimp [T0]; ring
          _ ≤ δ := hb0
  have hpair := m7_pair_compare_of_close_lval (flow := flow) (N := N) (s := s)
    (row := row) hrow hN hlpos hlh
    (γ₁ := fun r => backgroundPath α χ row flow.Φ n s N i j t k r Z)
    (γ₂ := fun r => backgroundPath α χ row flow.Φ n s N i j t p' r Z)
    (z₁ := Z k) (z₂ := Z p')
    (by simpa [δ, H] using hclose)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r hr
    have h := (hpair r (by simpa [H] using hr)).1
    simpa [M7BackgroundPairCompare, lval, H, m7BgRelPos, m7BgRelVel,
      m7IndRelPos, m7IndRelVel, independentRel, independentPath] using h
  · intro r hr
    have h := (hpair r (by simpa [H] using hr)).2.1
    simpa [M7BackgroundPairCompare, lval, H, m7BgRelPos, m7BgRelVel,
      m7IndRelPos, m7IndRelVel, independentRel, independentPath] using h
  · intro r hr
    have h := (hpair r (by simpa [H] using hr)).2.2.1
    simpa [M7BackgroundPairCompare, lval, H, m7BgRelPos, m7BgRelVel,
      m7IndRelPos, m7IndRelVel, independentRel, independentPath] using h
  · intro r hr
    have h := (hpair r (by simpa [H] using hr)).2.2.2
    simpa [M7BackgroundPairCompare, lval, H, m7BgRelPos, m7BgRelVel,
      m7IndRelPos, m7IndRelVel, independentRel, independentPath] using h

end RieszChaos.ProofsB.S11Migrate.M7
