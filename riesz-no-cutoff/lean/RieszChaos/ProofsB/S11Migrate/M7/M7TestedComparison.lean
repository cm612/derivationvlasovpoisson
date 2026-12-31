module

public import RieszChaos.ProofsB.S11Migrate.M7.M7TestedCloseness
public import RieszChaos.ProofsB.S5.S5Majorant
public import RieszChaos.ProofsB.S5.S5PositionFactor

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Real BigOperators ContDiff InnerProductSpace

namespace RieszChaos.ProofsB.S11Migrate.M7

open RieszChaos
open RieszChaos.ProofsB
open RieszChaos.ProofsB.S5Additive

/-- Conversion from `b'`-scaled phase closeness to `b`-scaled phase
closeness (the two scalings differ by the positive scalar `b'/b`). -/
lemma m7_scalePhase_coarse_eq_smul (row : ScalesRow) {N : ℕ} (hN : 1 ≤ N) (z : Phase) :
    scalePhase (signB row N) (signH row N) z =
      (signBPrime row N / signB row N) •
        scalePhase (signBPrime row N) (signH row N) z := by
  rcases z with ⟨x, v⟩
  have hb : signB row N ≠ 0 := (signB_pos' row hN).ne'
  have hbp : signBPrime row N ≠ 0 := (signBPrime_pos' row hN).ne'
  have hh : signH row N ≠ 0 := (signH_pos'' row hN).ne'
  apply Prod.ext
  · ext i
    simp only [scalePhase, Prod.smul_fst, smul_smul]
    field_simp [hb, hbp]
  · ext i
    simp only [scalePhase, Prod.smul_snd, smul_smul]
    field_simp [hb, hbp, hh]

lemma m7_scalePhase_coarse_norm_eq (row : ScalesRow) {N : ℕ} (hN : 1 ≤ N) (z : Phase) :
    ‖scalePhase (signB row N) (signH row N) z‖ =
      (signBPrime row N / signB row N) *
        ‖scalePhase (signBPrime row N) (signH row N) z‖ := by
  rw [m7_scalePhase_coarse_eq_smul row hN z, norm_smul, Real.norm_eq_abs]
  rw [abs_of_pos (div_pos (signBPrime_pos' row hN) (signB_pos' row hN))]

/-- If the actual relative path is within `b`-scaled distance
`δ = 1/(4(p+1))` of the independent relative path, then the four
perturbed-path comparisons of `M7TestedStepComparison` hold pointwise. -/
lemma m7_pair_compare_of_coarse_close
    {α T : ℝ} {f : ℝ → Phase → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {N : ℕ} {s : ℝ}
    (hrow : IsSignScaleRow row) (hN : 1 ≤ N)
    {γ₁ γ₂ : ℝ → Phase} {z₁ z₂ : Phase}
    (hclose : ∀ r ∈ Set.Icc (0 : ℝ) (signH row N),
      ‖scalePhase (signB row N) (signH row N)
        ((γ₁ r - γ₂ r) -
          (independentPath flow.Φ s r z₁ - independentPath flow.Φ s r z₂))‖ ≤
        1 / (4 * (predictionP row + 1))) :
    ∀ r ∈ Set.Icc (0 : ℝ) (signH row N),
      (predictionM row N (signB row N)
          (position (γ₁ r - γ₂ r)) (velocity (γ₁ r - γ₂ r)) ≤
        9 * predictionM row N (signB row N)
          (position (independentPath flow.Φ s r z₁ - independentPath flow.Φ s r z₂))
          (velocity (independentPath flow.Φ s r z₁ - independentPath flow.Φ s r z₂))) ∧
      (predictionRadius row N (signB row N) (velocity (γ₁ r - γ₂ r)) ≤
        (5 / 4 : ℝ) * predictionRadius row N (signB row N)
          (velocity (independentPath flow.Φ s r z₁ - independentPath flow.Φ s r z₂))) ∧
      ((3 / 4 : ℝ) * predictionRadius row N (signB row N)
          (velocity (independentPath flow.Φ s r z₁ - independentPath flow.Φ s r z₂)) ≤
        predictionRadius row N (signB row N) (velocity (γ₁ r - γ₂ r))) ∧
      (‖position (γ₁ r - γ₂ r) -
          position (independentPath flow.Φ s r z₁ - independentPath flow.Φ s r z₂)‖ ≤
        predictionRadius row N (signB row N)
          (velocity (independentPath flow.Φ s r z₁ - independentPath flow.Φ s r z₂)) / 4) := by
  have hd : (row.d : ℝ) < 1 := by
    rcases hrow with rfl | rfl <;> norm_num [scalesRowSubcritical, scalesRowCoulomb]
  have hPpos : 0 < predictionP row := predictionP_pos_s1 hd
  have hbpos : 0 < signB row N := signB_pos' row hN
  have hhpos : 0 < signH row N := signH_pos'' row hN
  have hlh : signB row N ≤ signH row N :=
    (signBPrime_le_signB_le_signH row hrow hN).2
  let δ : ℝ := 1 / (4 * (predictionP row + 1))
  have hδpos : 0 < δ := by dsimp [δ]; positivity
  have hδle4 : δ ≤ 1 / 4 := by
    dsimp [δ]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [hPpos]
  have hPδ : predictionP row * δ ≤ 1 / 4 := by
    have hden : 0 < 4 * (predictionP row + 1) := by positivity
    have heq : predictionP row * δ = predictionP row / (4 * (predictionP row + 1)) := by
      dsimp [δ]; ring
    rw [heq, div_le_iff₀ hden]
    nlinarith [hPpos]
  intro r hr
  let relA : Phase := γ₁ r - γ₂ r
  let relI : Phase :=
    independentPath flow.Φ s r z₁ - independentPath flow.Φ s r z₂
  have hsc := hclose r hr
  have hsc' := hsc
  rw [norm_scalePhase_eq hbpos hhpos] at hsc'
  have hmax : max (‖position (relA - relI)‖ / signB row N)
      ((signH row N / signB row N) * ‖velocity (relA - relI)‖) ≤ δ := by
    simpa [relA, relI, δ] using hsc'
  have h1 : ‖position (relA - relI)‖ / signB row N ≤ δ :=
    (le_max_left _ _).trans hmax
  have h2 : (signH row N / signB row N) * ‖velocity (relA - relI)‖ ≤ δ :=
    (le_max_right _ _).trans hmax
  have hpos : ‖position (relA - relI)‖ ≤ signB row N * δ := by
    rw [div_le_iff₀ hbpos] at h1
    nlinarith [h1]
  have hvel : ‖velocity (relA - relI)‖ ≤ (signB row N / signH row N) * δ := by
    have hmul := mul_le_mul_of_nonneg_left h2
      (div_nonneg hbpos.le hhpos.le)
    have heq : (signB row N / signH row N) *
        ((signH row N / signB row N) * ‖velocity (relA - relI)‖) =
        ‖velocity (relA - relI)‖ := by
      field_simp [hbpos.ne', hhpos.ne']
    rw [← heq]
    exact hmul
  have hpos_sub : position relA - position relI = position (relA - relI) := by
    simp [position]
  have hvel_sub : velocity relA - velocity relI = velocity (relA - relI) := by
    simp [velocity]
  have hYdiff : ‖position relA - position relI‖ ≤ signB row N * δ := by
    rw [hpos_sub]; exact hpos
  have hWdiff : ‖velocity relA - velocity relI‖ ≤
      (signB row N / signH row N) * δ := by
    rw [hvel_sub]; exact hvel
  let Ya : Pos := position relA
  let Wa : Pos := velocity relA
  let Yi : Pos := position relI
  let Wi : Pos := velocity relI
  have hRdiff : ‖predictionRadius row N (signB row N) Wa -
      predictionRadius row N (signB row N) Wi‖ ≤ predictionP row * signB row N * δ := by
    calc ‖predictionRadius row N (signB row N) Wa -
            predictionRadius row N (signB row N) Wi‖
        ≤ predictionP row * signH row N * ‖Wa - Wi‖ :=
          predictionRadius_lipschitz_predictionP row hd hN hbpos hlh Wa Wi
      _ ≤ predictionP row * signH row N *
            ((signB row N / signH row N) * δ) := by
          gcongr
      _ = predictionP row * signB row N * δ := by
          field_simp [hhpos.ne']
  have hRdiff_le : ‖predictionRadius row N (signB row N) Wa -
      predictionRadius row N (signB row N) Wi‖ ≤ signB row N / 4 := by
    refine hRdiff.trans ?_
    have h := mul_le_mul_of_nonneg_left hPδ hbpos.le
    nlinarith [h]
  have hYdiff_le : ‖Ya - Yi‖ ≤ signB row N / 4 := by
    have h := mul_le_mul_of_nonneg_left hδle4 hbpos.le
    have h' : ‖Ya - Yi‖ ≤ signB row N * δ := by simpa [Ya, Yi] using hYdiff
    nlinarith [h, h']
  have hRWi_ge : signB row N ≤ predictionRadius row N (signB row N) Wi :=
    predictionRadius_ge_lval row hd hN hbpos hlh Wi
  have hYclose : ‖Ya - Yi‖ ≤ predictionRadius row N (signB row N) Wi / 4 := by
    have h := hYdiff_le
    linarith [hRWi_ge]
  have hRabs : |predictionRadius row N (signB row N) Wa -
      predictionRadius row N (signB row N) Wi| ≤ predictionRadius row N (signB row N) Wi / 4 := by
    have h := hRdiff_le
    have h1 : signB row N / 4 ≤ predictionRadius row N (signB row N) Wi / 4 := by
      linarith [hRWi_ge]
    rw [← Real.norm_eq_abs]
    exact h.trans h1
  have hRle := abs_le.mp hRabs
  have hBlo : (3 / 4 : ℝ) * predictionRadius row N (signB row N) Wi ≤
      predictionRadius row N (signB row N) Wa := by linarith [hRle.1]
  have hBhi : predictionRadius row N (signB row N) Wa ≤
      (5 / 4 : ℝ) * predictionRadius row N (signB row N) Wi := by linarith [hRle.2]
  have hRWi_pos : 0 < predictionRadius row N (signB row N) Wi :=
    predictionRadius_pos row hN hbpos Wi
  have hbaseI_pos : 0 < predictionRadius row N (signB row N) Wi + ‖Yi‖ :=
    add_pos_of_pos_of_nonneg hRWi_pos (norm_nonneg Yi)
  have hbase_diff : |(predictionRadius row N (signB row N) Wa + ‖Ya‖) -
      (predictionRadius row N (signB row N) Wi + ‖Yi‖)| ≤
      (predictionRadius row N (signB row N) Wi + ‖Yi‖) / 2 := by
    have htri : |(predictionRadius row N (signB row N) Wa + ‖Ya‖) -
        (predictionRadius row N (signB row N) Wi + ‖Yi‖)| ≤
        |predictionRadius row N (signB row N) Wa - predictionRadius row N (signB row N) Wi| +
        |‖Ya‖ - ‖Yi‖| := by
      have h := abs_add_le
        (predictionRadius row N (signB row N) Wa - predictionRadius row N (signB row N) Wi)
        (‖Ya‖ - ‖Yi‖)
      have hsub : (predictionRadius row N (signB row N) Wa + ‖Ya‖) -
          (predictionRadius row N (signB row N) Wi + ‖Yi‖) =
          (predictionRadius row N (signB row N) Wa - predictionRadius row N (signB row N) Wi) +
            (‖Ya‖ - ‖Yi‖) := by ring
      rw [hsub]
      exact h
    have hnormdiff : |‖Ya‖ - ‖Yi‖| ≤ ‖Ya - Yi‖ := abs_norm_sub_norm_le Ya Yi
    have hstep1 : |(predictionRadius row N (signB row N) Wa + ‖Ya‖) -
        (predictionRadius row N (signB row N) Wi + ‖Yi‖)| ≤
        predictionRadius row N (signB row N) Wi / 4 + signB row N / 4 :=
      htri.trans (add_le_add hRabs (hnormdiff.trans hYdiff_le))
    have hstep2 : predictionRadius row N (signB row N) Wi / 4 + signB row N / 4 ≤
        predictionRadius row N (signB row N) Wi / 2 := by linarith [hRWi_ge]
    have hstep3 : predictionRadius row N (signB row N) Wi / 2 ≤
        (predictionRadius row N (signB row N) Wi + ‖Yi‖) / 2 := by
      linarith [norm_nonneg Yi]
    exact hstep1.trans (hstep2.trans hstep3)
  have hbaseA_ge : (predictionRadius row N (signB row N) Wi + ‖Yi‖) / 2 ≤
      predictionRadius row N (signB row N) Wa + ‖Ya‖ := by
    have h1 := (abs_le.mp hbase_diff).1
    linarith
  let e : ℝ := -3 + (row.d : ℝ)
  have hdnn : 0 ≤ (row.d : ℝ) := by
    rcases hrow with rfl | rfl <;> norm_num [scalesRowSubcritical, scalesRowCoulomb]
  have hexp : e ≤ 0 := by dsimp [e]; linarith
  have hneg_le : -e ≤ 3 := by dsimp [e]; linarith
  have hpow : (predictionRadius row N (signB row N) Wa + ‖Ya‖) ^ e ≤
      ((predictionRadius row N (signB row N) Wi + ‖Yi‖) / 2) ^ e :=
    Real.rpow_le_rpow_of_nonpos (half_pos hbaseI_pos) hbaseA_ge hexp
  have hdiv : ((predictionRadius row N (signB row N) Wi + ‖Yi‖) / 2) ^ e =
      (predictionRadius row N (signB row N) Wi + ‖Yi‖) ^ e * (2 : ℝ) ^ (-e) := by
    rw [Real.div_rpow hbaseI_pos.le (by norm_num : (0 : ℝ) ≤ 2), div_eq_mul_inv,
      ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
  have h2pow : (2 : ℝ) ^ (-e) ≤ 8 := by
    have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hneg_le
    norm_num at h ⊢
    exact h
  have hbaseI_nn : 0 ≤ (predictionRadius row N (signB row N) Wi + ‖Yi‖) ^ e :=
    Real.rpow_nonneg hbaseI_pos.le e
  have hpow8 : (predictionRadius row N (signB row N) Wa + ‖Ya‖) ^ e ≤
      8 * (predictionRadius row N (signB row N) Wi + ‖Yi‖) ^ e := by
    calc (predictionRadius row N (signB row N) Wa + ‖Ya‖) ^ e
        ≤ ((predictionRadius row N (signB row N) Wi + ‖Yi‖) / 2) ^ e := hpow
      _ = (predictionRadius row N (signB row N) Wi + ‖Yi‖) ^ e * (2 : ℝ) ^ (-e) := hdiv
      _ ≤ (predictionRadius row N (signB row N) Wi + ‖Yi‖) ^ e * 8 :=
          mul_le_mul_of_nonneg_left h2pow hbaseI_nn
      _ = 8 * (predictionRadius row N (signB row N) Wi + ‖Yi‖) ^ e := by ring
  have hMcomp : predictionM row N (signB row N) Ya Wa ≤
      9 * predictionM row N (signB row N) Yi Wi := by
    change 1 + (predictionRadius row N (signB row N) Wa + ‖Ya‖) ^ e ≤
      9 * (1 + (predictionRadius row N (signB row N) Wi + ‖Yi‖) ^ e)
    nlinarith [hpow8, hbaseI_nn]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [Ya, Wa, Yi, Wi, relA, relI] using hMcomp
  · simpa [Wa, Wi, relA, relI] using hBhi
  · simpa [Wa, Wi, relA, relI] using hBlo
  · simpa [Ya, Yi, relA, relI] using hYclose

/-- The exact tested-step comparison target holds eventually in `N`,
uniformly in `s ∈ [0,T]`, on the one-row good event, for the actual
`testedPath`/`backgroundPath` and `mathcalTs`. -/
theorem m7TestedStepComparison_eventually
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    (flow : IndependentVlasovFlow α T f) {n : ℕ}
    (hα : IsRieszExponent α) (hf : SgcPath α T f) (hχ : SmoothCutoff χ)
    (hrow : IsSignScaleRow row) (hdα : (row.d : ℝ) ≤ 2 - α) :
    ∀ᶠ N : ℕ in atTop,
      ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ (i j : Fin N) (Z : Config N),
        PredictionGoodRow 1 α T f χ row flow s N Z →
          M7TestedStepComparison α T f χ row flow n s N i j Z := by
  have hd : (row.d : ℝ) < 1 := by
    rcases hrow with rfl | rfl <;> norm_num [scalesRowSubcritical, scalesRowCoulomb]
  let δ : ℝ := 1 / (4 * (predictionP row + 1))
  have hδpos : 0 < δ := by
    dsimp [δ]
    have hPpos : 0 < predictionP row := predictionP_pos_s1 hd
    positivity
  let Mbig : ℝ := 1 / δ + 1
  have hMbig_pos : 0 < Mbig := by
    dsimp [Mbig]; positivity
  have hbundle := cut_repeat_eventually_local_smallness_bundle row hrow
    (M := forceOrderOneMajorant α χ hχ row) (C := 1) zero_le_one
  have hbundle_big := cut_repeat_eventually_local_smallness_bundle row hrow
    (M := Mbig) (C := 1) zero_le_one
  filter_upwards [hbundle, hbundle_big, eventually_ge_atTop (1 : ℕ)] with N hcore hbig hN
  -- the coarse scaled bound `2 T_0 + 2 (b'/b) T_1 ≤ δ`
  have hEsmall : 2 * predictionTarget row N 0 +
      2 * (signBPrime row N / signB row N) * predictionTarget row N 1 ≤ δ := by
    have hbpos : 0 < signB row N := signB_pos' row hN
    have hb'pos : 0 < signBPrime row N := signBPrime_pos' row hN
    have hx : predictionTarget row N 0 ≤ 1 / (36 * Mbig) := by
      have h := hbig.1
      have h' : (36 * Mbig) * predictionTarget row N 0 ≤ 1 := by
        simpa [mul_assoc] using h
      rw [le_div_iff₀ (by positivity)]
      nlinarith [h']
    have hy : (signBPrime row N / signB row N) * predictionTarget row N 1 ≤
        1 / (36 * Mbig) := by
      have h' := hbig.2.2.2.2.1
      have h'' : 36 * Mbig * predictionTarget row N 1 ≤
          signB row N / signBPrime row N := by
        simpa using h'
      have hr : 0 ≤ signBPrime row N / signB row N :=
        div_nonneg hb'pos.le hbpos.le
      have hmul := mul_le_mul_of_nonneg_left h'' hr
      have hcancel : (signBPrime row N / signB row N) *
          (signB row N / signBPrime row N) = 1 := by
        field_simp [hbpos.ne', hb'pos.ne']
      have h1 : (36 * Mbig) *
          ((signBPrime row N / signB row N) * predictionTarget row N 1) ≤ 1 := by
        calc (36 * Mbig) *
              ((signBPrime row N / signB row N) * predictionTarget row N 1)
            = (signBPrime row N / signB row N) *
                (36 * Mbig * predictionTarget row N 1) := by ring
          _ ≤ (signBPrime row N / signB row N) *
                (signB row N / signBPrime row N) := hmul
          _ = 1 := hcancel
      rw [le_div_iff₀ (by positivity)]
      nlinarith [h1]
    have hE9 : 2 * predictionTarget row N 0 +
        2 * ((signBPrime row N / signB row N) * predictionTarget row N 1) ≤
        1 / (9 * Mbig) := by
      have h1 : 2 * predictionTarget row N 0 ≤ 2 * (1 / (36 * Mbig)) := by
        nlinarith [hx]
      have h2 : 2 * ((signBPrime row N / signB row N) * predictionTarget row N 1) ≤
          2 * (1 / (36 * Mbig)) := by
        nlinarith [hy]
      have hsum := add_le_add h1 h2
      have heq : 2 * (1 / (36 * Mbig)) + 2 * (1 / (36 * Mbig)) =
          1 / (9 * Mbig) := by
        field_simp [hMbig_pos.ne']
        ring
      nlinarith [hsum, heq]
    have hMge : 1 / δ ≤ Mbig := by dsimp [Mbig]; linarith
    have h9δpos : 0 < 9 / δ := by positivity
    have hcmp : 1 / (9 * Mbig) ≤ δ / 9 := by
      calc 1 / (9 * Mbig) ≤ 1 / (9 / δ) :=
            one_div_le_one_div_of_le h9δpos (by
              have hmul9 := mul_le_mul_of_nonneg_left hMge (by norm_num : (0 : ℝ) ≤ 9)
              simpa [div_eq_mul_inv] using hmul9)
        _ = δ / 9 := by field_simp [hδpos.ne']
    have hδ9 : δ / 9 ≤ δ := by nlinarith [hδpos]
    have hEsmall' : 2 * predictionTarget row N 0 +
        2 * (signBPrime row N / signB row N) * predictionTarget row N 1 ≤
        1 / (9 * Mbig) := by
      simpa [mul_assoc] using hE9
    exact hEsmall'.trans (hcmp.trans hδ9)
  intro s hs i j Z hgood
  obtain ⟨htest, hbg⟩ := m7_paths_close_all_row (n := n) flow hα hf hχ hrow hdα hN hs i j Z
    hgood hcore
  have hcoarse_all : ∀ (t : ℕ) (k : Fin N), k ∈ predictionIndexSet i j →
      ∀ r ∈ Set.Icc (0 : ℝ) (signH row N),
      ‖scalePhase (signB row N) (signH row N)
        ((testedPath α χ row flow.Φ n s N i j i t r Z -
            backgroundPath α χ row flow.Φ n s N i j n k r Z) -
          (independentPath flow.Φ s r (Z i) - independentPath flow.Φ s r (Z k)))‖ ≤ δ := by
    intro t k hk r hr
    have hA := htest t r hr
    have hB := hbg k r hr
    have hsplit : scalePhase (signBPrime row N) (signH row N)
        ((testedPath α χ row flow.Φ n s N i j i t r Z -
            backgroundPath α χ row flow.Φ n s N i j n k r Z) -
          (independentPath flow.Φ s r (Z i) - independentPath flow.Φ s r (Z k))) =
        scalePhase (signBPrime row N) (signH row N)
          (testedPath α χ row flow.Φ n s N i j i t r Z -
            independentPath flow.Φ s r (Z i)) -
        scalePhase (signBPrime row N) (signH row N)
          (backgroundPath α χ row flow.Φ n s N i j n k r Z -
            independentPath flow.Φ s r (Z k)) := by
      have hXeq : (testedPath α χ row flow.Φ n s N i j i t r Z -
            backgroundPath α χ row flow.Φ n s N i j n k r Z) -
          (independentPath flow.Φ s r (Z i) - independentPath flow.Φ s r (Z k)) =
          (testedPath α χ row flow.Φ n s N i j i t r Z -
            independentPath flow.Φ s r (Z i)) -
          (backgroundPath α χ row flow.Φ n s N i j n k r Z -
            independentPath flow.Φ s r (Z k)) := by abel
      rw [hXeq, scalePhase_sub]
    have hb'norm : ‖scalePhase (signBPrime row N) (signH row N)
        ((testedPath α χ row flow.Φ n s N i j i t r Z -
            backgroundPath α χ row flow.Φ n s N i j n k r Z) -
          (independentPath flow.Φ s r (Z i) - independentPath flow.Φ s r (Z k)))‖ ≤
        2 * (signB row N / signBPrime row N) * predictionTarget row N 0 +
          2 * predictionTarget row N 1 := by
      rw [hsplit]
      exact (norm_sub_le _ _).trans (add_le_add hA hB)
    rw [m7_scalePhase_coarse_norm_eq row hN]
    calc (signBPrime row N / signB row N) *
          ‖scalePhase (signBPrime row N) (signH row N)
            ((testedPath α χ row flow.Φ n s N i j i t r Z -
                backgroundPath α χ row flow.Φ n s N i j n k r Z) -
              (independentPath flow.Φ s r (Z i) - independentPath flow.Φ s r (Z k)))‖
        ≤ (signBPrime row N / signB row N) *
            (2 * (signB row N / signBPrime row N) * predictionTarget row N 0 +
              2 * predictionTarget row N 1) := by
          refine mul_le_mul_of_nonneg_left hb'norm ?_
          exact div_nonneg (signBPrime_pos' row hN).le (signB_pos' row hN).le
      _ = 2 * predictionTarget row N 0 +
          2 * (signBPrime row N / signB row N) * predictionTarget row N 1 := by
          have hbpos : 0 < signB row N := signB_pos' row hN
          have hb'pos : 0 < signBPrime row N := signBPrime_pos' row hN
          field_simp [hbpos.ne', hb'pos.ne']
      _ ≤ δ := hEsmall
  have hpair_all : ∀ (t : ℕ) (k : Fin N), k ∈ predictionIndexSet i j →
      ∀ r ∈ Set.Icc (0 : ℝ) (signH row N),
        (predictionM row N (signB row N)
            (position ((testedPath α χ row flow.Φ n s N i j i t r Z -
                backgroundPath α χ row flow.Φ n s N i j n k r Z)))
            (velocity ((testedPath α χ row flow.Φ n s N i j i t r Z -
                backgroundPath α χ row flow.Φ n s N i j n k r Z))) ≤
          9 * predictionM row N (signB row N)
            (position (independentPath flow.Φ s r (Z i) - independentPath flow.Φ s r (Z k)))
            (velocity (independentPath flow.Φ s r (Z i) - independentPath flow.Φ s r (Z k)))) ∧
        (predictionRadius row N (signB row N)
              (velocity ((testedPath α χ row flow.Φ n s N i j i t r Z -
                backgroundPath α χ row flow.Φ n s N i j n k r Z))) ≤
          (5 / 4 : ℝ) * predictionRadius row N (signB row N)
            (velocity (independentPath flow.Φ s r (Z i) - independentPath flow.Φ s r (Z k)))) ∧
        ((3 / 4 : ℝ) * predictionRadius row N (signB row N)
              (velocity (independentPath flow.Φ s r (Z i) - independentPath flow.Φ s r (Z k))) ≤
          predictionRadius row N (signB row N)
            (velocity ((testedPath α χ row flow.Φ n s N i j i t r Z -
              backgroundPath α χ row flow.Φ n s N i j n k r Z)))) ∧
        (‖position ((testedPath α χ row flow.Φ n s N i j i t r Z -
              backgroundPath α χ row flow.Φ n s N i j n k r Z)) -
            position (independentPath flow.Φ s r (Z i) - independentPath flow.Φ s r (Z k))‖ ≤
          predictionRadius row N (signB row N)
            (velocity (independentPath flow.Φ s r (Z i) - independentPath flow.Φ s r (Z k))) / 4) := by
    intro t k hk r hr
    exact m7_pair_compare_of_coarse_close (flow := flow) (N := N) (s := s)
      (row := row) hrow hN
      (γ₁ := fun r => testedPath α χ row flow.Φ n s N i j i t r Z)
      (γ₂ := fun r => backgroundPath α χ row flow.Φ n s N i j n k r Z)
      (z₁ := Z i) (z₂ := Z k)
      (fun r hr => by simpa [δ] using hcoarse_all t k hk r hr) r hr
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t k hk r hr
    have h := (hpair_all t k hk r hr).1
    simpa [testedStepRelPos, testedStepRelVel, testedStepIndPos, testedStepIndVel,
      independentRel, independentPath] using h
  · intro t k hk r hr
    have h := (hpair_all t k hk r hr).2.1
    simpa [testedStepRelPos, testedStepRelVel, testedStepIndPos, testedStepIndVel,
      independentRel, independentPath] using h
  · intro t k hk r hr
    have h := (hpair_all t k hk r hr).2.2.1
    simpa [testedStepRelPos, testedStepRelVel, testedStepIndPos, testedStepIndVel,
      independentRel, independentPath] using h
  · intro t k hk r hr
    have h := (hpair_all t k hk r hr).2.2.2
    simpa [testedStepRelPos, testedStepRelVel, testedStepIndPos, testedStepIndVel,
      independentRel, independentPath] using h

end RieszChaos.ProofsB.S11Migrate.M7
