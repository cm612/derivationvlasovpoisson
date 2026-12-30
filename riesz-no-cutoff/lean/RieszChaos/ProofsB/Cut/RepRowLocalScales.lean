module

public import RieszChaos.ProofsB.S5.ForceDeriv.S5ForceDerivExplicit
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

namespace RieszChaos.ProofsB

open Set Filter
open scoped Topology

private lemma cut_repeat_tendsto_nat_rpow_zero_of_neg {e : ℝ} (he : e < 0) :
    Tendsto (fun N : ℕ => (N : ℝ) ^ e) atTop (𝓝 0) := by
  have h := (tendsto_rpow_neg_atTop (neg_pos.mpr he)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  simpa [Function.comp_def] using h

private lemma cut_repeat_signB_div_signBPrime_eq_rpow (row : ScalesRow) {N : ℕ} (hN : 1 ≤ N) :
    signB row N / signBPrime row N =
      (N : ℝ) ^ ((row.bPrime : ℝ) - (row.b : ℝ)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  unfold signB signBPrime lengthScale
  rw [← Real.rpow_sub hNpos]
  congr 1
  ring

private lemma cut_repeat_signBPrime_div_signB_eq_rpow (row : ScalesRow) {N : ℕ} (hN : 1 ≤ N) :
    signBPrime row N / signB row N =
      (N : ℝ) ^ ((row.b : ℝ) - (row.bPrime : ℝ)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  unfold signB signBPrime lengthScale
  rw [← Real.rpow_sub hNpos]
  congr 1
  ring

private lemma cut_repeat_tendsto_predictionTarget_zero_zero
    (row : ScalesRow) (hrow : IsSignScaleRow row) :
    Tendsto (fun N : ℕ => predictionTarget row N 0) atTop (𝓝 0) := by
  have he : -predictionA0 row + predictionKappa < 0 := by
    rcases hrow with rfl | rfl <;>
      norm_num [predictionA0, predictionKappa, scalesRowSubcritical, scalesRowCoulomb]
  simpa only [predictionTarget, if_true] using cut_repeat_tendsto_nat_rpow_zero_of_neg he

def cut_repeat_LocalSmallnessCore (row : ScalesRow) (N : ℕ) (C Cq0 Cq1 : ℝ) : Prop :=
  36 * Cq0 * C * predictionTarget row N 0 ≤ 1 ∧
  signBPrime row N *
      (2 * (2 * (signB row N / signBPrime row N) *
        (C * predictionTarget row N 0))) *
      (predictionP row + 1) ≤ signB row N / 2 ∧
  18 * Cq1 *
      (2 * (signB row N / signBPrime row N) *
        (C * predictionTarget row N 0)) ≤ 1 ∧
  signBPrime row N *
      (2 * (2 * (signB row N / signBPrime row N) *
        (C * predictionTarget row N 0))) *
      (predictionP row + 1) ≤ signBPrime row N / 2 ∧
  36 * Cq0 * (C * predictionTarget row N 1) ≤
      signB row N / signBPrime row N ∧
  signBPrime row N *
      (2 * max
        (2 * (signB row N / signBPrime row N) *
          (C * predictionTarget row N 0))
        (2 * (C * predictionTarget row N 1))) *
      (predictionP row + 1) ≤ signB row N / 2 ∧
  9 * Cq0 * ((C + 1) * predictionTarget row N 0) < 1 ∧
  signBPrime row N *
      (2 * (signB row N / signBPrime row N) *
          (C * predictionTarget row N 0) +
        2 * (C * predictionTarget row N 1)) *
      (predictionP row + 1) ≤ signB row N / 4

/-- `a_0 + b - b' > κ`, i.e. `b' - b - a_0 + κ < 0`, in both rows. -/
private lemma cut_repeat_predictionA0_add_b_sub_bPrime_gt_kappa
    (row : ScalesRow) (hrow : IsSignScaleRow row) :
    predictionKappa < predictionA0 row + (row.b : ℝ) - (row.bPrime : ℝ) := by
  unfold predictionA0 predictionKappa
  rcases hrow with rfl | rfl <;>
    norm_num [scalesRowSubcritical, scalesRowCoulomb]

/-- `predictionTarget N 0 * (b/b') → 0` using `b' - b - a_0 + κ < 0`. -/
private lemma cut_repeat_predictionTarget_zero_mul_ratio_tendsto_zero
    (row : ScalesRow) (hrow : IsSignScaleRow row) :
    Tendsto (fun N : ℕ =>
      predictionTarget row N 0 * (signB row N / signBPrime row N))
      atTop (𝓝 0) := by
  have hexp : (row.bPrime : ℝ) - (row.b : ℝ) +
      (-predictionA0 row + predictionKappa) < 0 := by
    have h := cut_repeat_predictionA0_add_b_sub_bPrime_gt_kappa row hrow
    linarith
  have hlim := cut_repeat_tendsto_nat_rpow_zero_of_neg hexp
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    exact_mod_cast (show 0 < N by omega)
  rw [cut_repeat_signB_div_signBPrime_eq_rpow row hN]
  simp only [predictionTarget, ↓reduceIte]
  rw [← Real.rpow_add hNpos]
  congr 1
  ring

/-- `predictionTarget N 1 * (b'/b) → 0` using `a_1 + κ < b' - b`. -/
private lemma cut_repeat_predictionTarget_one_mul_invRatio_tendsto_zero
    (row : ScalesRow) (hrow : IsSignScaleRow row) :
    Tendsto (fun N : ℕ =>
      predictionTarget row N 1 * (signBPrime row N / signB row N))
      atTop (𝓝 0) := by
  have hexp : ((row.b : ℝ) - (row.bPrime : ℝ)) +
      (predictionA1 row + predictionKappa) < 0 := by
    have hm := predictionA1_add_two_kappa_lt_bPrime_sub_b row hrow
    have hk := predictionKappa_pos
    linarith
  have hlim := cut_repeat_tendsto_nat_rpow_zero_of_neg hexp
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    exact_mod_cast (show 0 < N by omega)
  rw [cut_repeat_signBPrime_div_signB_eq_rpow row hN]
  simp only [predictionTarget]
  have hite : (if (1 : Fin 2) = 0 then
        (N : ℝ) ^ (-predictionA0 row + predictionKappa)
      else (N : ℝ) ^ (predictionA1 row + predictionKappa)) =
      (N : ℝ) ^ (predictionA1 row + predictionKappa) := by
    rw [ite_eq_right]
    decide
  rw [hite, ← Real.rpow_add hNpos]
  congr 1
  ring

/-- If `f N → 0`, then eventually `a * f N ≤ 1`. -/
private lemma cut_repeat_eventually_const_mul_le_one
    {a : ℝ} {f : ℕ → ℝ}
    (hf : Tendsto f atTop (𝓝 0)) :
    ∀ᶠ N : ℕ in atTop, a * f N ≤ 1 := by
  have h : Tendsto (fun N : ℕ => a * f N) atTop (𝓝 0) := by
    simpa using hf.const_mul a
  exact (h.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))).mono
    fun _ hN => le_of_lt hN

/-- If `f N → 0`, then eventually `a * f N < 1`. -/
private lemma cut_repeat_eventually_const_mul_lt_one
    {a : ℝ} {f : ℕ → ℝ}
    (hf : Tendsto f atTop (𝓝 0)) :
    ∀ᶠ N : ℕ in atTop, a * f N < 1 := by
  have h : Tendsto (fun N : ℕ => a * f N) atTop (𝓝 0) := by
    simpa using hf.const_mul a
  exact h.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))

/-- For either scale row and fixed `M` and `C ≥ 0`, all eight smallness
conditions of the Local package hold eventually with both constants majorised
by `M`; in particular `Kloc = 9 M (C+1) N^{-a₀+κ} < 1` eventually. -/
theorem cut_repeat_eventually_local_smallness_bundle
    (row : ScalesRow) (hrow : IsSignScaleRow row)
    {M C : ℝ} (hC : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, cut_repeat_LocalSmallnessCore row N C M M := by
  have hd : (row.d : ℝ) < 1 := by
    rcases hrow with rfl | rfl <;>
      norm_num [scalesRowSubcritical, scalesRowCoulomb]
  have hPpos : 0 < predictionP row := predictionP_pos_s1 hd
  have hP1pos : 0 < predictionP row + 1 := by linarith
  have hNge1 : ∀ᶠ N : ℕ in atTop, 1 ≤ N := eventually_ge_atTop 1
  have hT0lim : Tendsto (fun N : ℕ => predictionTarget row N 0) atTop (𝓝 0) :=
    cut_repeat_tendsto_predictionTarget_zero_zero row hrow
  have hT0Rlim := cut_repeat_predictionTarget_zero_mul_ratio_tendsto_zero row hrow
  have hT1Rlim := cut_repeat_predictionTarget_one_mul_invRatio_tendsto_zero row hrow
  -- primitive eventual bounds
  have hp1 : ∀ᶠ N : ℕ in atTop,
      18 * C * (predictionP row + 1) * predictionTarget row N 0 ≤ 1 :=
    cut_repeat_eventually_const_mul_le_one (f := fun N => predictionTarget row N 0) hT0lim
  have hp2 : ∀ᶠ N : ℕ in atTop,
      18 * C * (predictionP row + 1) *
        (predictionTarget row N 0 * (signB row N / signBPrime row N)) ≤ 1 :=
    cut_repeat_eventually_const_mul_le_one
      (f := fun N => predictionTarget row N 0 * (signB row N / signBPrime row N))
      hT0Rlim
  have hp3 : ∀ᶠ N : ℕ in atTop,
      18 * C * (predictionP row + 1) *
        (predictionTarget row N 1 * (signBPrime row N / signB row N)) ≤ 1 :=
    cut_repeat_eventually_const_mul_le_one
      (f := fun N => predictionTarget row N 1 * (signBPrime row N / signB row N))
      hT1Rlim
  have hp4 : ∀ᶠ N : ℕ in atTop,
      36 * M * C * predictionTarget row N 0 ≤ 1 :=
    cut_repeat_eventually_const_mul_le_one (f := fun N => predictionTarget row N 0) hT0lim
  have hp5 : ∀ᶠ N : ℕ in atTop,
      36 * M * C *
        (predictionTarget row N 0 * (signB row N / signBPrime row N)) ≤ 1 :=
    cut_repeat_eventually_const_mul_le_one
      (f := fun N => predictionTarget row N 0 * (signB row N / signBPrime row N))
      hT0Rlim
  have hp6 : ∀ᶠ N : ℕ in atTop,
      36 * M * C *
        (predictionTarget row N 1 * (signBPrime row N / signB row N)) ≤ 1 :=
    cut_repeat_eventually_const_mul_le_one
      (f := fun N => predictionTarget row N 1 * (signBPrime row N / signB row N))
      hT1Rlim
  have hp7 : ∀ᶠ N : ℕ in atTop,
      9 * M * (C + 1) * predictionTarget row N 0 < 1 :=
    cut_repeat_eventually_const_mul_lt_one (f := fun N => predictionTarget row N 0) hT0lim
  filter_upwards [hNge1, hp1, hp2, hp3, hp4, hp5, hp6, hp7]
    with N hN hp1 hp2 hp3 hp4 hp5 hp6 hp7
  rw [cut_repeat_LocalSmallnessCore]
  have hBpos : 0 < signB row N := signB_pos' row hN
  have hB'pos : 0 < signBPrime row N := signBPrime_pos' row hN
  have hRpos : 0 < signB row N / signBPrime row N := div_pos hBpos hB'pos
  have hT0pos : 0 < predictionTarget row N 0 := predictionTarget_pos row hrow hN 0
  have hT1pos : 0 < predictionTarget row N 1 := predictionTarget_pos row hrow hN 1
  have hP1nonneg : 0 ≤ predictionP row + 1 := hP1pos.le
  -- helper: `8 C P₁ T₀ ≤ 1` and `8 C P₁ (T₀ b/b') ≤ 1`
  have h8 : 8 * C * (predictionP row + 1) * predictionTarget row N 0 ≤ 1 := by
    have hnn : 0 ≤ C * (predictionP row + 1) * predictionTarget row N 0 := by
      positivity
    nlinarith [hp1, hnn]
  have h8R : 8 * C * (predictionP row + 1) *
      (predictionTarget row N 0 * (signB row N / signBPrime row N)) ≤ 1 := by
    have hnn : 0 ≤ C * (predictionP row + 1) *
        (predictionTarget row N 0 * (signB row N / signBPrime row N)) := by
      positivity
    nlinarith [hp2, hnn]
  have h8inv : 8 * C * (predictionP row + 1) *
      (predictionTarget row N 1 * (signBPrime row N / signB row N)) ≤ 1 := by
    have hnn : 0 ≤ C * (predictionP row + 1) *
        (predictionTarget row N 1 * (signBPrime row N / signB row N)) := by
      positivity
    nlinarith [hp3, hnn]
  have h16 : 16 * C * (predictionP row + 1) * predictionTarget row N 0 ≤ 1 := by
    have hnn : 0 ≤ C * (predictionP row + 1) * predictionTarget row N 0 := by
      positivity
    nlinarith [hp1, hnn]
  have h16inv : 16 * C * (predictionP row + 1) *
      (predictionTarget row N 1 * (signBPrime row N / signB row N)) ≤ 1 := by
    have hnn : 0 ≤ C * (predictionP row + 1) *
        (predictionTarget row N 1 * (signBPrime row N / signB row N)) := by
      positivity
    nlinarith [hp3, hnn]
  have hleft_maj :
      signBPrime row N *
          (2 * (2 * (signB row N / signBPrime row N) *
            (C * predictionTarget row N 0))) *
          (predictionP row + 1) =
        4 * signB row N * C * predictionTarget row N 0 *
          (predictionP row + 1) := by
    field_simp [hB'pos.ne']
    ring
  have hBrel : signB row N =
      signBPrime row N * (signB row N / signBPrime row N) := by
    field_simp [hB'pos.ne']
  refine ⟨hp4, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- hεmaj
    rw [hleft_maj]
    have hmul := mul_le_mul_of_nonneg_left h8 hBpos.le
    nlinarith [hmul, hBpos]
  · -- hsmall_fine
    have hEq : 18 * M *
        (2 * (signB row N / signBPrime row N) *
          (C * predictionTarget row N 0)) =
        36 * M * C *
          (predictionTarget row N 0 * (signB row N / signBPrime row N)) := by ring
    rw [hEq]
    exact hp5
  · -- hεmaj_fine
    rw [hleft_maj, hBrel]
    have hmul := mul_le_mul_of_nonneg_left h8R hB'pos.le
    nlinarith [hmul, hB'pos]
  · -- hsmall_test1
    have hcancel : (signB row N / signBPrime row N) *
        (signBPrime row N / signB row N) = 1 := by
      field_simp [hBpos.ne', hB'pos.ne']
    have hmul := mul_le_mul_of_nonneg_left hp6 hRpos.le
    have hrew : 36 * M * (C * predictionTarget row N 1) =
        (signB row N / signBPrime row N) *
          (36 * M * C *
            (predictionTarget row N 1 * (signBPrime row N / signB row N))) := by
      field_simp [hBpos.ne', hB'pos.ne']
    rw [hrew]
    simpa using hmul
  · -- hεmaj_test
    let d : ℝ := 2 * signBPrime row N * (predictionP row + 1)
    have hdpos : 0 < d := by
      dsimp [d]
      positivity
    let aTerm : ℝ := 2 * (signB row N / signBPrime row N) *
      (C * predictionTarget row N 0)
    let bTerm : ℝ := 2 * (C * predictionTarget row N 1)
    have hda : d * aTerm ≤ signB row N / 2 := by
      have hEq : d * aTerm = 4 * signB row N * C *
          predictionTarget row N 0 * (predictionP row + 1) := by
        dsimp [d, aTerm]
        field_simp [hB'pos.ne']
        ring
      rw [hEq]
      have hmul := mul_le_mul_of_nonneg_left h8 (show 0 ≤ signB row N / 2 by positivity)
      nlinarith [hmul, hBpos]
    have hdb : d * bTerm ≤ signB row N / 2 := by
      have hEq : d * bTerm = 4 * signBPrime row N * C *
          predictionTarget row N 1 * (predictionP row + 1) := by
        dsimp [d, bTerm]
        ring
      rw [hEq]
      have hEq2 : 4 * signBPrime row N * C * predictionTarget row N 1 *
          (predictionP row + 1) =
          (signB row N / 2) *
            (8 * C * (predictionP row + 1) *
              (predictionTarget row N 1 * (signBPrime row N / signB row N))) := by
        field_simp [hBpos.ne']
        ring
      rw [hEq2]
      refine mul_le_of_le_one_right (by positivity) ?_
      exact h8inv
    have hdmax : d * max aTerm bTerm ≤ signB row N / 2 := by
      rcases le_total aTerm bTerm with hab | hba
      · rw [max_eq_right hab]; exact hdb
      · rw [max_eq_left hba]; exact hda
    have hgoalEq : signBPrime row N *
        (2 * max
          (2 * (signB row N / signBPrime row N) *
            (C * predictionTarget row N 0))
          (2 * (C * predictionTarget row N 1))) *
        (predictionP row + 1) =
        d * max aTerm bTerm := by
      dsimp [d, aTerm, bTerm]
      ring
    rw [hgoalEq]
    exact hdmax
  · -- hsmallK
    have hEq : 9 * M * ((C + 1) * predictionTarget row N 0) =
        9 * M * (C + 1) * predictionTarget row N 0 := by ring
    rw [hEq]
    exact hp7
  · -- hεsmall
    have hEq : signBPrime row N *
        (2 * (signB row N / signBPrime row N) *
            (C * predictionTarget row N 0) +
          2 * (C * predictionTarget row N 1)) *
        (predictionP row + 1) =
        2 * signB row N * C * predictionTarget row N 0 *
          (predictionP row + 1) +
        2 * signBPrime row N * C * predictionTarget row N 1 *
          (predictionP row + 1) := by
      field_simp [hB'pos.ne']
    rw [hEq]
    have h1 : 2 * signB row N * C * predictionTarget row N 0 *
        (predictionP row + 1) ≤ signB row N / 8 := by
      have hmul := mul_le_mul_of_nonneg_left h16 (show 0 ≤ signB row N / 8 by positivity)
      nlinarith [hmul, hBpos]
    have h2 : 2 * signBPrime row N * C * predictionTarget row N 1 *
        (predictionP row + 1) ≤ signB row N / 8 := by
      have hmul := mul_le_mul_of_nonneg_left h16inv (show 0 ≤ signB row N / 8 by positivity)
      have hEq' : (signB row N / 8) *
          (16 * C * (predictionP row + 1) *
            (predictionTarget row N 1 * (signBPrime row N / signB row N))) =
          2 * signBPrime row N * C * predictionTarget row N 1 *
            (predictionP row + 1) := by
        field_simp [hBpos.ne']
        ring
      rw [hEq'] at hmul
      simpa using hmul
    linarith

end RieszChaos.ProofsB
