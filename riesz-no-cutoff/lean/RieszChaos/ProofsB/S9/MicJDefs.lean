module

public import RieszChaos.ProofsB.S4.S4GoodDefs
public import RieszChaos.ProofsB.S4.S4Aux
public import RieszChaos.ProofsB.S3.GoodAux
public import RieszChaos.ProofsB.S1.Scale

/-!
# S9: the matrix `J^l` and the deterministic comparison `J^l ≤ H^l`

This file defines the symmetric non-negative zero-diagonal matrix `J^l` of
TeX 1576–1585 and proves the deterministic comparison `J^l ≤ H^l` using
`B_l / rho_l ≤ h`.  The two expectation estimates of `eq:J` are in the
companion files.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology InnerProductSpace BigOperators

namespace RieszChaos

/-- The integrand, in the offset variable `u`, of the matrix `J^l` of TeX 1576. -/
noncomputable def predictionJBracket (row : ScalesRow) (N : ℕ) (lval : ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (z₁ z₂ : Phase) (u : ℝ) : ℝ :=
  let Y : Pos := position (independentRel Φ s u z₁ z₂)
  let W : Pos := velocity (independentRel Φ s u z₁ z₂)
  u * predictionM row N lval Y W +
    (if ‖Y‖ ≤ 3 * predictionRadius row N lval W then (1 : ℝ) else 0) /
      (predictionRho row N lval W *
        predictionRadius row N lval W ^ (2 - (row.d : ℝ)))

/-- The matrix entry `J^l_{ik}` (without the diagonal exception), TeX 1576. -/
noncomputable def predictionJAt (C : ℝ) (row : ScalesRow) (N : ℕ) (lval : ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (z₁ z₂ : Phase) : ℝ :=
  (C / (N : ℝ)) *
    ∫ u in (0 : ℝ)..(signH row N),
      predictionJBracket row N lval Φ s z₁ z₂ u

/-- The symmetric non-negative zero-diagonal matrix `J^l` of TeX 1576. -/
noncomputable def predictionJ (C : ℝ) (row : ScalesRow) (N : ℕ) (lval : ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (i k : Fin N) (Z : Config N) : ℝ :=
  if i = k then 0 else predictionJAt C row N lval Φ s (Z i) (Z k)

lemma predictionJ_diag (C : ℝ) (row : ScalesRow) (N : ℕ) (lval : ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (i : Fin N) (Z : Config N) :
    predictionJ C row N lval Φ s i i Z = 0 := by
  simp [predictionJ]

lemma predictionJAt_symm (C : ℝ) (row : ScalesRow) (N : ℕ) (lval : ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (z₁ z₂ : Phase) :
    predictionJAt C row N lval Φ s z₁ z₂ = predictionJAt C row N lval Φ s z₂ z₁ := by
  unfold predictionJAt
  congr 1
  apply intervalIntegral.integral_congr
  intro u _
  dsimp only [predictionJBracket]
  simp only [predictionM, predictionRadius, predictionRho, independentRel, position, velocity,
    Prod.fst_sub, Prod.snd_sub, norm_sub_rev]
  rfl

lemma predictionJ_symm (C : ℝ) (row : ScalesRow) (N : ℕ) (lval : ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (i k : Fin N) (Z : Config N) :
    predictionJ C row N lval Φ s i k Z = predictionJ C row N lval Φ s k i Z := by
  unfold predictionJ
  by_cases h : i = k
  · subst h; simp
  · have h' : k ≠ i := fun hk => h hk.symm
    simp [h, h', predictionJAt_symm]

/-- Pointwise domination of the bracket of `J^l` by `65 h M^l`. -/
lemma predictionJBracket_le {row : ScalesRow} (hrow : IsSignScaleRow row)
    {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hl : 0 < lval)
    (hlh : lval ≤ signH row N) (Y W : Pos) {u : ℝ}
    (hu0 : 0 ≤ u) (huh : u ≤ signH row N) :
    u * predictionM row N lval Y W +
        (if ‖Y‖ ≤ 3 * predictionRadius row N lval W then (1 : ℝ) else 0) /
          (predictionRho row N lval W *
            predictionRadius row N lval W ^ (2 - (row.d : ℝ)))
      ≤ 65 * signH row N * predictionM row N lval Y W := by
  have hdrow : 0 ≤ (row.d : ℝ) ∧ (row.d : ℝ) < 1 := by
    rcases hrow with rfl | rfl <;> norm_num [scalesRowSubcritical, scalesRowCoulomb]
  obtain ⟨hd0, hd1⟩ := hdrow
  let h : ℝ := signH row N
  let B : ℝ := predictionRadius row N lval W
  let ρ : ℝ := predictionRho row N lval W
  let M : ℝ := predictionM row N lval Y W
  have hhpos : 0 < h := signH_pos' row hN
  have hhle1 : h ≤ 1 := signH_le_one' row hrow hN
  have hBpos : 0 < B := predictionRadius_pos row hN hl W
  have hρpos : 0 < ρ := predictionRho_pos row N lval W (predictionTheta_pos row hN hl)
  have hBle : B ≤ h := predictionRadius_le_signH (row := row) hd1 hN hl hlh W
  have hBle1 : B ≤ 1 := le_trans hBle hhle1
  have hMge1 : 1 ≤ M := predictionM_ge_one row hN hl Y W
  have hMnn : 0 ≤ M := le_trans zero_le_one hMge1
  have huM : u * M ≤ h * M :=
    mul_le_mul_of_nonneg_right (by simpa [h] using huh) hMnn
  have hind : (if ‖Y‖ ≤ 3 * B then (1 : ℝ) else 0) / (ρ * B ^ (2 - (row.d : ℝ)))
      ≤ 64 * h * M := by
    by_cases hY : ‖Y‖ ≤ 3 * B
    · rw [if_pos hY]
      have hsum_le : B + ‖Y‖ ≤ 4 * B := by linarith [norm_nonneg Y]
      have hsum_pos : 0 < B + ‖Y‖ := add_pos_of_pos_of_nonneg hBpos (norm_nonneg Y)
      have he : -3 + (row.d : ℝ) ≤ 0 := by linarith
      have hpow_le : (4 * B) ^ (-3 + (row.d : ℝ)) ≤
          (B + ‖Y‖) ^ (-3 + (row.d : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos hsum_pos hsum_le he
      have hmulpow : (4 * B) ^ (-3 + (row.d : ℝ)) =
          4 ^ (-3 + (row.d : ℝ)) * B ^ (-3 + (row.d : ℝ)) :=
        Real.mul_rpow (by norm_num) hBpos.le
      have h4ge : (1 / 64 : ℝ) ≤ 4 ^ (-3 + (row.d : ℝ)) := by
        have h4 := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 4)
          (show (-3 : ℝ) ≤ -3 + (row.d : ℝ) by linarith)
        have h4' : (4 : ℝ) ^ (-3 : ℝ) = 1 / 64 := by
          rw [Real.rpow_neg (by norm_num)]; norm_num
        simpa [h4'] using h4
      have hBpow_ge1 : 1 ≤ B ^ (-3 + (row.d : ℝ)) := by
        exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos hBpos hBle1 he
      have hterm : (1 / 64 : ℝ) * B ^ (-3 + (row.d : ℝ)) ≤
          (B + ‖Y‖) ^ (-3 + (row.d : ℝ)) := by
        calc (1 / 64 : ℝ) * B ^ (-3 + (row.d : ℝ))
            ≤ 4 ^ (-3 + (row.d : ℝ)) * B ^ (-3 + (row.d : ℝ)) :=
              mul_le_mul_of_nonneg_right h4ge (Real.rpow_nonneg hBpos.le _)
          _ = (4 * B) ^ (-3 + (row.d : ℝ)) := hmulpow.symm
          _ ≤ (B + ‖Y‖) ^ (-3 + (row.d : ℝ)) := hpow_le
      have hMterm : (1 / 64 : ℝ) * B ^ (-3 + (row.d : ℝ)) ≤ M := by
        have hMdef : M = 1 + (B + ‖Y‖) ^ (-3 + (row.d : ℝ)) := rfl
        rw [hMdef]
        have hnonneg : 0 ≤ (B + ‖Y‖) ^ (-3 + (row.d : ℝ)) :=
          Real.rpow_nonneg hsum_pos.le _
        have h1 : (1 / 64 : ℝ) * B ^ (-3 + (row.d : ℝ)) ≤
            B ^ (-3 + (row.d : ℝ)) := by
          nlinarith [hBpow_ge1]
        linarith
      have hBpow_le : B ^ (-3 + (row.d : ℝ)) ≤ 64 * M := by
        have := mul_le_mul_of_nonneg_left hMterm (by norm_num : (0 : ℝ) ≤ 64)
        nlinarith
      have hratio : B / ρ ≤ h := by
        simpa [B, ρ, h] using predictionRadius_div_predictionRho_le (row := row) hd1 hN hl hlh W
      have hden_eq : 1 / (ρ * B ^ (2 - (row.d : ℝ))) =
          (B / ρ) * B ^ (-3 + (row.d : ℝ)) := by
        have hBne : B ≠ 0 := hBpos.ne'
        have h3 : B ^ (3 - (row.d : ℝ)) = B * B ^ (2 - (row.d : ℝ)) := by
          have hadd := Real.rpow_add hBpos (2 - (row.d : ℝ)) (1 : ℝ)
          have h31 : (2 - (row.d : ℝ)) + 1 = 3 - (row.d : ℝ) := by ring
          rw [h31, Real.rpow_one] at hadd
          exact hadd.trans (mul_comm _ _)
        have heq : -3 + (row.d : ℝ) = -(3 - (row.d : ℝ)) := by ring
        have hpowpos : B ^ (3 - (row.d : ℝ)) ≠ 0 :=
          (Real.rpow_pos_of_pos hBpos _).ne'
        rw [heq, Real.rpow_neg hBpos.le, one_div, h3]
        field_simp [hBne, hρpos.ne', hpowpos]
      calc 1 / (ρ * B ^ (2 - (row.d : ℝ)))
          = (B / ρ) * B ^ (-3 + (row.d : ℝ)) := hden_eq
        _ ≤ h * (64 * M) := by
            gcongr
        _ = 64 * h * M := by ring
    · rw [if_neg hY, zero_div]
      positivity
  calc u * M + (if ‖Y‖ ≤ 3 * B then (1 : ℝ) else 0) / (ρ * B ^ (2 - (row.d : ℝ)))
      ≤ h * M + 64 * h * M := add_le_add huM hind
    _ = 65 * h * M := by ring
    _ = 65 * signH row N * predictionM row N lval Y W := rfl

variable {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}

/-- Continuity in the offset of an independent path on `[0,h]` for `h ≤ 1`. -/
lemma continuousOn_independentPath_s9 (hframe : IsVlasovFrame α T f Φ)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) {h : ℝ} (hh0 : 0 ≤ h) (hh1 : h ≤ 1)
    (z : Phase) :
    ContinuousOn (fun u : ℝ => Φ (s + u) s z) (Set.Icc (0 : ℝ) h) := by
  have hsprof : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  have h0prof : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith [hs.1, hs.2]⟩
  have hc := hframe.characteristics.contDiffOn.continuousOn
  have hmapcont : ContinuousOn (fun u : ℝ => (s + u, Φ 0 s z)) (Set.Icc (0 : ℝ) h) :=
    ((continuous_const.add continuous_id).continuousOn).prodMk continuous_const.continuousOn
  have hmaps : Set.MapsTo (fun u : ℝ => (s + u, Φ 0 s z)) (Set.Icc (0 : ℝ) h)
      (profileTimeInterval T ×ˢ (Set.univ : Set Phase)) := by
    intro u hu
    refine ⟨⟨?_, ?_⟩, mem_univ _⟩
    · linarith [hs.1, hu.1]
    · linarith [hs.2, hu.2, hh1]
  have hcomp := hc.comp hmapcont hmaps
  refine hcomp.congr ?_
  intro u hu
  have huprof : s + u ∈ profileTimeInterval T := by
    refine ⟨?_, ?_⟩
    · linarith [hs.1, hu.1]
    · linarith [hs.2, hu.2, hh1]
  exact (hframe.characteristics.composition (s + u) huprof 0 h0prof s hsprof z).symm

/-- Continuity in the offset of `predictionMAt` along the independent relative path. -/
lemma continuousOn_predictionMAt_independent (hframe : IsVlasovFrame α T f Φ)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) {row : ScalesRow}
    {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hl : 0 < lval)
    (hrow : IsSignScaleRow row) (z₁ z₂ : Phase) :
    ContinuousOn (fun u : ℝ =>
      predictionMAt row N lval Φ s u z₁ z₂) (Set.Icc (0 : ℝ) (signH row N)) := by
  have hh0 : 0 ≤ signH row N := (signH_pos' row hN).le
  have hh1 : signH row N ≤ 1 := signH_le_one' row hrow hN
  have hc1 : ContinuousOn (fun u : ℝ => Φ (s + u) s z₁)
      (Set.Icc (0 : ℝ) (signH row N)) :=
    continuousOn_independentPath_s9 hframe hs hh0 hh1 z₁
  have hc2 : ContinuousOn (fun u : ℝ => Φ (s + u) s z₂)
      (Set.Icc (0 : ℝ) (signH row N)) :=
    continuousOn_independentPath_s9 hframe hs hh0 hh1 z₂
  have hrel : ContinuousOn (fun u : ℝ => independentRel Φ s u z₁ z₂)
      (Set.Icc (0 : ℝ) (signH row N)) := hc1.sub hc2
  have hpair : ContinuousOn (fun u : ℝ =>
      (position (independentRel Φ s u z₁ z₂), velocity (independentRel Φ s u z₁ z₂)))
      (Set.Icc (0 : ℝ) (signH row N)) :=
    (continuous_fst.comp_continuousOn hrel).prodMk (continuous_snd.comp_continuousOn hrel)
  exact (continuous_predictionM row hN hl).comp_continuousOn hpair

/-- Measurability in `u` of the independent relative path at fixed marks. -/
lemma measurable_independentRel_u (flow : IndependentVlasovFlow α T f) (s : ℝ)
    (z₁ z₂ : Phase) :
    Measurable (fun u : ℝ => independentRel flow.Φ s u z₁ z₂) := by
  have hmap : Measurable (fun u : ℝ => ((s + u, s), z₁)) :=
    ((measurable_const.add measurable_id).prodMk measurable_const).prodMk measurable_const
  have hψ := flow.measurable.comp hmap
  have hmap2 : Measurable (fun u : ℝ => ((s + u, s), z₂)) :=
    ((measurable_const.add measurable_id).prodMk measurable_const).prodMk measurable_const
  have hψ2 := flow.measurable.comp hmap2
  exact hψ.sub hψ2

/-- Measurability in `u` of the bracket of `J^l` at fixed marks. -/
lemma measurable_predictionJBracket_u (flow : IndependentVlasovFlow α T f) (s : ℝ)
    {row : ScalesRow} {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hl : 0 < lval)
    (z₁ z₂ : Phase) :
    Measurable (fun u : ℝ => predictionJBracket row N lval flow.Φ s z₁ z₂ u) := by
  have hrel := measurable_independentRel_u (flow := flow) s z₁ z₂
  have hY : Measurable (fun u : ℝ => position (independentRel flow.Φ s u z₁ z₂)) :=
    measurable_fst.comp hrel
  have hW : Measurable (fun u : ℝ => velocity (independentRel flow.Φ s u z₁ z₂)) :=
    measurable_snd.comp hrel
  have hθ : 0 < predictionTheta row N lval := predictionTheta_pos row hN hl
  have hBcont : Continuous (fun W : Pos => predictionRadius row N lval W) :=
    (contDiff_predictionRadius row N lval hθ).continuous
  have hρcont : Continuous (fun W : Pos => predictionRho row N lval W) :=
    (contDiff_predictionRho row N lval hθ).continuous
  have hB : Measurable (fun u : ℝ => predictionRadius row N lval (velocity (independentRel flow.Φ s u z₁ z₂))) :=
    hBcont.measurable.comp hW
  have hρ : Measurable (fun u : ℝ => predictionRho row N lval (velocity (independentRel flow.Φ s u z₁ z₂))) :=
    hρcont.measurable.comp hW
  have hM : Measurable (fun u : ℝ => predictionM row N lval
      (position (independentRel flow.Φ s u z₁ z₂))
      (velocity (independentRel flow.Φ s u z₁ z₂))) := by
    have hpair : Measurable (fun u : ℝ =>
        (position (independentRel flow.Φ s u z₁ z₂),
         velocity (independentRel flow.Φ s u z₁ z₂))) := hY.prodMk hW
    exact (measurable_predictionM row N lval).comp hpair
  have h3B : Measurable (fun u : ℝ =>
      (3 : ℝ) * predictionRadius row N lval (velocity (independentRel flow.Φ s u z₁ z₂))) :=
    measurable_const.mul hB
  have hset : MeasurableSet {u : ℝ | ‖position (independentRel flow.Φ s u z₁ z₂)‖ ≤
      3 * predictionRadius row N lval (velocity (independentRel flow.Φ s u z₁ z₂))} := by
    exact measurableSet_le hY.norm h3B
  have hind : Measurable (fun u : ℝ =>
      (if ‖position (independentRel flow.Φ s u z₁ z₂)‖ ≤
          3 * predictionRadius row N lval (velocity (independentRel flow.Φ s u z₁ z₂))
        then (1 : ℝ) else 0)) :=
    Measurable.ite hset measurable_const measurable_const
  have hpow : Measurable (fun u : ℝ =>
      predictionRadius row N lval (velocity (independentRel flow.Φ s u z₁ z₂)) ^
        (2 - (row.d : ℝ))) :=
    hB.pow_const _
  have hden : Measurable (fun u : ℝ =>
      predictionRho row N lval (velocity (independentRel flow.Φ s u z₁ z₂)) *
        predictionRadius row N lval (velocity (independentRel flow.Φ s u z₁ z₂)) ^
          (2 - (row.d : ℝ))) := hρ.mul hpow
  have hterm : Measurable (fun u : ℝ =>
      (if ‖position (independentRel flow.Φ s u z₁ z₂)‖ ≤
          3 * predictionRadius row N lval (velocity (independentRel flow.Φ s u z₁ z₂))
        then (1 : ℝ) else 0) /
        (predictionRho row N lval (velocity (independentRel flow.Φ s u z₁ z₂)) *
          predictionRadius row N lval (velocity (independentRel flow.Φ s u z₁ z₂)) ^
            (2 - (row.d : ℝ)))) := hind.div hden
  exact (measurable_id.mul hM).add hterm

lemma predictionH_nonneg_s9 {row : ScalesRow} {N : ℕ} (hN : 1 ≤ N) {lval : ℝ}
    (hl : 0 < lval) (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (i k : Fin N) (Z : Config N) :
    0 ≤ predictionH row N lval Φ s i k Z := by
  unfold predictionH
  refine mul_nonneg (div_nonneg (signH_pos' row hN).le (by positivity)) ?_
  refine intervalIntegral.integral_nonneg (signH_pos' row hN).le ?_
  intro u _
  have hM := predictionM_ge_one row hN hl
    (position (independentRel Φ s u (Z i) (Z k)))
    (velocity (independentRel Φ s u (Z i) (Z k)))
  simpa [predictionMAt] using le_trans zero_le_one hM

/-- The pair version of the deterministic comparison `J^l ≤ 65 C H^l` of TeX 1576–1585. -/
lemma predictionJAt_le_predictionHAt (flow : IndependentVlasovFlow α T f)
    (hframe : IsVlasovFrame α T f flow.Φ)
    {row : ScalesRow} (hrow : IsSignScaleRow row)
    {N : ℕ} (hN : 1 ≤ N) {C : ℝ} (hC : 0 ≤ C) {lval : ℝ}
    (hlval : IsS2Radius row N lval)
    (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) T) (z₁ z₂ : Phase) :
    predictionJAt C row N lval flow.Φ s z₁ z₂ ≤
      65 * C * predictionHAt row N lval flow.Φ s z₁ z₂ := by
  have hlpos : 0 < lval := by
    rcases hlval with hl | hl <;> rw [hl]
    · exact signB_pos' row hN
    · exact signBPrime_pos' row hN
  have hlh : lval ≤ signH row N := by
    rcases hlval with hl | hl <;> rw [hl]
    · exact signB_le_signH row hrow hN
    · exact signBPrime_le_signH row hrow hN
  have hh0 : 0 ≤ signH row N := (signH_pos' row hN).le
  have hh1 : signH row N ≤ 1 := signH_le_one' row hrow hN
  unfold predictionJAt predictionHAt
  let Mfun : ℝ → ℝ := fun u =>
    predictionM row N lval
      (position (independentRel flow.Φ s u z₁ z₂))
      (velocity (independentRel flow.Φ s u z₁ z₂))
  have hMcont : ContinuousOn Mfun (Set.Icc (0 : ℝ) (signH row N)) := by
    simpa [Mfun, predictionMAt] using
      continuousOn_predictionMAt_independent (hframe := hframe) (hs := hs)
        (row := row) hN hlpos hrow z₁ z₂
  have hM_int : IntervalIntegrable Mfun volume (0 : ℝ) (signH row N) :=
    ContinuousOn.intervalIntegrable_of_Icc hh0 hMcont
  have hg_meas : Measurable (fun u : ℝ =>
      predictionJBracket row N lval flow.Φ s z₁ z₂ u) :=
    measurable_predictionJBracket_u (flow := flow) s hN hlpos z₁ z₂
  have hg_int : IntervalIntegrable
      (fun u : ℝ => predictionJBracket row N lval flow.Φ s z₁ z₂ u)
      volume (0 : ℝ) (signH row N) := by
    refine IntervalIntegrable.mono_fun' (hM_int.const_mul (65 * signH row N))
      (hg_meas.aestronglyMeasurable.mono_measure Measure.restrict_le_self) ?_
    have hae : ∀ᵐ u ∂(volume.restrict (Set.uIoc 0 (signH row N))),
        u ∈ Set.Icc (0 : ℝ) (signH row N) := by
      rw [uIoc_of_le hh0]
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      exact ⟨le_of_lt hu.1, hu.2⟩
    filter_upwards [hae] with u hu
    have hnn : 0 ≤ predictionJBracket row N lval flow.Φ s z₁ z₂ u := by
      unfold predictionJBracket
      have hMnn : 0 ≤ predictionM row N lval
          (position (independentRel flow.Φ s u z₁ z₂))
          (velocity (independentRel flow.Φ s u z₁ z₂)) := by
        have := predictionM_ge_one row hN hlpos
          (position (independentRel flow.Φ s u z₁ z₂))
          (velocity (independentRel flow.Φ s u z₁ z₂))
        linarith
      have hYnn : 0 ≤ u * predictionM row N lval
          (position (independentRel flow.Φ s u z₁ z₂))
          (velocity (independentRel flow.Φ s u z₁ z₂)) :=
        mul_nonneg hu.1 hMnn
      have hdenpos : 0 < predictionRho row N lval
            (velocity (independentRel flow.Φ s u z₁ z₂)) *
          predictionRadius row N lval
            (velocity (independentRel flow.Φ s u z₁ z₂)) ^ (2 - (row.d : ℝ)) := by
        have hdrow : 0 ≤ (row.d : ℝ) ∧ (row.d : ℝ) < 1 := by
          rcases hrow with rfl | rfl <;> norm_num [scalesRowSubcritical, scalesRowCoulomb]
        have hρ := predictionRho_pos row N lval
          (velocity (independentRel flow.Φ s u z₁ z₂)) (predictionTheta_pos row hN hlpos)
        have hB := predictionRadius_pos row hN hlpos
          (velocity (independentRel flow.Φ s u z₁ z₂))
        have hpow : 0 < predictionRadius row N lval
            (velocity (independentRel flow.Φ s u z₁ z₂)) ^ (2 - (row.d : ℝ)) :=
          Real.rpow_pos_of_pos hB _
        positivity
      have htermnn : 0 ≤ (if ‖position (independentRel flow.Φ s u z₁ z₂)‖ ≤
          3 * predictionRadius row N lval
            (velocity (independentRel flow.Φ s u z₁ z₂))
          then (1 : ℝ) else 0) /
          (predictionRho row N lval
            (velocity (independentRel flow.Φ s u z₁ z₂)) *
            predictionRadius row N lval
              (velocity (independentRel flow.Φ s u z₁ z₂)) ^ (2 - (row.d : ℝ))) := by
        have hnum : 0 ≤ (if ‖position (independentRel flow.Φ s u z₁ z₂)‖ ≤
            3 * predictionRadius row N lval
              (velocity (independentRel flow.Φ s u z₁ z₂))
            then (1 : ℝ) else 0) := by split_ifs <;> norm_num
        exact div_nonneg hnum hdenpos.le
      linarith
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    have hle := predictionJBracket_le hrow hN hlpos hlh
      (position (independentRel flow.Φ s u z₁ z₂))
      (velocity (independentRel flow.Φ s u z₁ z₂)) hu.1 hu.2
    simpa [predictionJBracket, Mfun] using hle
  have hpoint : ∀ u ∈ Set.Icc (0 : ℝ) (signH row N),
      predictionJBracket row N lval flow.Φ s z₁ z₂ u ≤
        65 * signH row N * Mfun u := by
    intro u hu
    exact predictionJBracket_le hrow hN hlpos hlh _ _ hu.1 hu.2
  have hint_le := intervalIntegral.integral_mono_on hh0 hg_int (hM_int.const_mul _) hpoint
  have hmul := mul_le_mul_of_nonneg_left hint_le (div_nonneg hC (by positivity : (0 : ℝ) ≤ N))
  calc (C / (N : ℝ)) *
        ∫ u in (0 : ℝ)..(signH row N),
          predictionJBracket row N lval flow.Φ s z₁ z₂ u
      ≤ (C / (N : ℝ)) *
          ∫ u in (0 : ℝ)..(signH row N), 65 * signH row N * Mfun u := hmul
    _ = 65 * C * ((signH row N / (N : ℝ)) *
          ∫ u in (0 : ℝ)..(signH row N), Mfun u) := by
        rw [intervalIntegral.integral_const_mul]
        ring
    _ = 65 * C * predictionHAt row N lval flow.Φ s z₁ z₂ := by
        simp [predictionHAt, predictionMAt, Mfun]

/-- The deterministic comparison `J^l_{ik} ≤ 65 C H^l_{ik}` of TeX 1576–1585. -/
theorem predictionJ_le_predictionH (flow : IndependentVlasovFlow α T f)
    (hframe : IsVlasovFrame α T f flow.Φ)
    {row : ScalesRow} (hrow : IsSignScaleRow row)
    {N : ℕ} (hN : 1 ≤ N) {C : ℝ} (hC : 0 ≤ C) {lval : ℝ}
    (hlval : IsS2Radius row N lval)
    (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) T) (i k : Fin N) (Z : Config N) :
    predictionJ C row N lval flow.Φ s i k Z ≤
      65 * C * predictionH row N lval flow.Φ s i k Z := by
  have hlpos : 0 < lval := by
    rcases hlval with hl | hl <;> rw [hl]
    · exact signB_pos' row hN
    · exact signBPrime_pos' row hN
  unfold predictionJ
  by_cases hik : i = k
  · rw [if_pos hik]
    have hHnonneg := predictionH_nonneg_s9 (row := row) hN hlpos flow.Φ s i k Z
    exact le_trans (by norm_num : (0 : ℝ) ≤ 0) (mul_nonneg (mul_nonneg (by norm_num) hC) hHnonneg)
  · rw [if_neg hik]
    have hpair := predictionJAt_le_predictionHAt flow hframe hrow hN hC hlval s hs (Z i) (Z k)
    simpa [predictionH, predictionMAt, predictionHAt] using hpair

end RieszChaos
