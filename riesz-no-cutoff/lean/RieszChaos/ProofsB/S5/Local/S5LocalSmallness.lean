module

public import RieszChaos.ProofsB.S5.Local.S5LocalGoodChain
public import RieszChaos.ProofsB.S5.Local.S5LocalRateArith
public import RieszChaos.ProofsB.StrongProfile.AlphaTwo.Closing
public import RieszChaos.ProofsB.IndependentFlowSupport

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Real BigOperators ContDiff InnerProductSpace

namespace RieszChaos


/-- The eight smallness hypotheses of `testedFamily_local_deriv_bounds_of_good`,
with the coarse force constant `Cq0` (`hQ₀.C 1`) and the fine constant `Cq1`
(`hQ₁.C 1`). -/
def LocalSmallnessCore (row : ScalesRow) (N : ℕ) (C Cq0 Cq1 : ℝ) : Prop :=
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
lemma predictionA0_add_b_sub_bPrime_gt_kappa
    (row : ScalesRow) (hrow : IsSignScaleRow row) :
    predictionKappa < predictionA0 row + (row.b : ℝ) - (row.bPrime : ℝ) := by
  unfold predictionA0 predictionKappa
  rcases hrow with rfl | rfl <;>
    norm_num [scalesRowSubcritical, scalesRowCoulomb]

lemma predictionA0_add_b_sub_bPrime_sub_kappa_subcritical :
    predictionA0 scalesRowSubcritical + (scalesRowSubcritical.b : ℝ) -
        (scalesRowSubcritical.bPrime : ℝ) - predictionKappa =
      761 / 1000000 := by
  unfold predictionA0 predictionKappa
  norm_num [scalesRowSubcritical]

lemma predictionA0_add_b_sub_bPrime_sub_kappa_coulomb :
    predictionA0 scalesRowCoulomb + (scalesRowCoulomb.b : ℝ) -
        (scalesRowCoulomb.bPrime : ℝ) - predictionKappa =
      99 / 100000 := by
  unfold predictionA0 predictionKappa
  norm_num [scalesRowCoulomb]

/-- `predictionTarget N 0 * (b/b') → 0` using `b' - b - a_0 + κ < 0`. -/
lemma predictionTarget_zero_mul_ratio_tendsto_zero
    (row : ScalesRow) (hrow : IsSignScaleRow row) :
    Tendsto (fun N : ℕ =>
      predictionTarget row N 0 * (signB row N / signBPrime row N))
      atTop (𝓝 0) := by
  have hexp : (row.bPrime : ℝ) - (row.b : ℝ) +
      (-predictionA0 row + predictionKappa) < 0 := by
    have h := predictionA0_add_b_sub_bPrime_gt_kappa row hrow
    linarith
  have hlim := tendsto_nat_rpow_zero_of_neg hexp
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    exact_mod_cast (show 0 < N by omega)
  rw [signB_div_signBPrime_eq_rpow row hN]
  simp only [predictionTarget, ↓reduceIte]
  rw [← Real.rpow_add hNpos]
  congr 1
  ring

/-- `predictionTarget N 1 * (b'/b) → 0` using `a_1 + κ < b' - b`. -/
lemma predictionTarget_one_mul_invRatio_tendsto_zero
    (row : ScalesRow) (hrow : IsSignScaleRow row) :
    Tendsto (fun N : ℕ =>
      predictionTarget row N 1 * (signBPrime row N / signB row N))
      atTop (𝓝 0) := by
  have hexp : ((row.b : ℝ) - (row.bPrime : ℝ)) +
      (predictionA1 row + predictionKappa) < 0 := by
    have hm := predictionA1_add_two_kappa_lt_bPrime_sub_b row hrow
    have hk := predictionKappa_pos
    linarith
  have hlim := tendsto_nat_rpow_zero_of_neg hexp
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    exact_mod_cast (show 0 < N by omega)
  rw [signBPrime_div_signB_eq_rpow row hN]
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
lemma eventually_const_mul_le_one
    {a : ℝ} {f : ℕ → ℝ}
    (hf : Tendsto f atTop (𝓝 0)) :
    ∀ᶠ N : ℕ in atTop, a * f N ≤ 1 := by
  have h : Tendsto (fun N : ℕ => a * f N) atTop (𝓝 0) := by
    simpa using hf.const_mul a
  exact (h.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))).mono
    fun _ hN => le_of_lt hN

/-- If `f N → 0`, then eventually `a * f N < 1`. -/
lemma eventually_const_mul_lt_one
    {a : ℝ} {f : ℕ → ℝ}
    (hf : Tendsto f atTop (𝓝 0)) :
    ∀ᶠ N : ℕ in atTop, a * f N < 1 := by
  have h : Tendsto (fun N : ℕ => a * f N) atTop (𝓝 0) := by
    simpa using hf.const_mul a
  exact h.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))

/-- For either scale row and fixed `M` and `C ≥ 0`, all eight smallness
conditions of the Local package hold eventually with both constants majorised
by `M`; in particular `Kloc = 9 M (C+1) N^{-a₀+κ} < 1` eventually. -/
theorem eventually_local_smallness_bundle
    (row : ScalesRow) (hrow : IsSignScaleRow row)
    {M C : ℝ} (hC : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, LocalSmallnessCore row N C M M := by
  have hd : (row.d : ℝ) < 1 := by
    rcases hrow with rfl | rfl <;>
      norm_num [scalesRowSubcritical, scalesRowCoulomb]
  have hPpos : 0 < predictionP row := predictionP_pos_s1 hd
  have hP1pos : 0 < predictionP row + 1 := by linarith
  have hNge1 : ∀ᶠ N : ℕ in atTop, 1 ≤ N := eventually_ge_atTop 1
  have hT0lim : Tendsto (fun N : ℕ => predictionTarget row N 0) atTop (𝓝 0) :=
    tendsto_predictionTarget_zero_zero row hrow
  have hT0Rlim := predictionTarget_zero_mul_ratio_tendsto_zero row hrow
  have hT1Rlim := predictionTarget_one_mul_invRatio_tendsto_zero row hrow
  -- primitive eventual bounds
  have hp1 : ∀ᶠ N : ℕ in atTop,
      18 * C * (predictionP row + 1) * predictionTarget row N 0 ≤ 1 :=
    eventually_const_mul_le_one (f := fun N => predictionTarget row N 0) hT0lim
  have hp2 : ∀ᶠ N : ℕ in atTop,
      18 * C * (predictionP row + 1) *
        (predictionTarget row N 0 * (signB row N / signBPrime row N)) ≤ 1 :=
    eventually_const_mul_le_one
      (f := fun N => predictionTarget row N 0 * (signB row N / signBPrime row N))
      hT0Rlim
  have hp3 : ∀ᶠ N : ℕ in atTop,
      18 * C * (predictionP row + 1) *
        (predictionTarget row N 1 * (signBPrime row N / signB row N)) ≤ 1 :=
    eventually_const_mul_le_one
      (f := fun N => predictionTarget row N 1 * (signBPrime row N / signB row N))
      hT1Rlim
  have hp4 : ∀ᶠ N : ℕ in atTop,
      36 * M * C * predictionTarget row N 0 ≤ 1 :=
    eventually_const_mul_le_one (f := fun N => predictionTarget row N 0) hT0lim
  have hp5 : ∀ᶠ N : ℕ in atTop,
      36 * M * C *
        (predictionTarget row N 0 * (signB row N / signBPrime row N)) ≤ 1 :=
    eventually_const_mul_le_one
      (f := fun N => predictionTarget row N 0 * (signB row N / signBPrime row N))
      hT0Rlim
  have hp6 : ∀ᶠ N : ℕ in atTop,
      36 * M * C *
        (predictionTarget row N 1 * (signBPrime row N / signB row N)) ≤ 1 :=
    eventually_const_mul_le_one
      (f := fun N => predictionTarget row N 1 * (signBPrime row N / signB row N))
      hT1Rlim
  have hp7 : ∀ᶠ N : ℕ in atTop,
      9 * M * (C + 1) * predictionTarget row N 0 < 1 :=
    eventually_const_mul_lt_one (f := fun N => predictionTarget row N 0) hT0lim
  filter_upwards [hNge1, hp1, hp2, hp3, hp4, hp5, hp6, hp7]
    with N hN hp1 hp2 hp3 hp4 hp5 hp6 hp7
  rw [LocalSmallnessCore]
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

/-- If both force constants `C 1` are bounded by `M`, the M-bundle yields
the eight smallness hypotheses with the actual structure constants. -/
lemma local_smallness_conditions_of_bundle
    {α : ℝ} {χ : ℝ → ℝ} {row : ScalesRow} (hrow : IsSignScaleRow row)
    {N : ℕ} (hN : 1 ≤ N) {M C : ℝ} (hC : 0 ≤ C)
    (hQ0 : PredictionScaledForceDerivInput α χ row N (signB row N) 1)
    (hQ1 : PredictionScaledForceDerivInput α χ row N (signBPrime row N) 1)
    (hQ0le : hQ0.C 1 ≤ M) (hQ1le : hQ1.C 1 ≤ M)
    (hb : LocalSmallnessCore row N C M M) :
    LocalSmallnessCore row N C (hQ0.C 1) (hQ1.C 1) := by
  have hBpos : 0 < signB row N := signB_pos' row hN
  have hB'pos : 0 < signBPrime row N := signBPrime_pos' row hN
  have hT0pos : 0 < predictionTarget row N 0 := predictionTarget_pos row hrow hN 0
  have hT1pos : 0 < predictionTarget row N 1 := predictionTarget_pos row hrow hN 1
  unfold LocalSmallnessCore at hb ⊢
  rcases hb with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  refine ⟨?_, h2, ?_, h4, ?_, h6, ?_, h8⟩
  · have hstep := mul_le_mul_of_nonneg_right hQ0le (mul_nonneg hC hT0pos.le)
    nlinarith [h1, hstep]
  · have hstep := mul_le_mul_of_nonneg_right hQ1le
      (by positivity : 0 ≤ 2 * (signB row N / signBPrime row N) *
        (C * predictionTarget row N 0))
    nlinarith [h3, hstep]
  · have hstep := mul_le_mul_of_nonneg_right hQ0le (mul_nonneg hC hT1pos.le)
    nlinarith [h5, hstep]
  · have hstep := mul_le_mul_of_nonneg_right hQ0le
      (by positivity : 0 ≤ (C + 1) * predictionTarget row N 0)
    have hstep9 : 9 * hQ0.C 1 * ((C + 1) * predictionTarget row N 0) ≤
        9 * M * ((C + 1) * predictionTarget row N 0) := by
      nlinarith [hstep]
    exact lt_of_le_of_lt hstep9 h7

/-- If both canonical order-one constants are uniformly bounded by `M`, then
eventually every admissible pair of `PredictionScaledForceDerivInput`
structures satisfies all eight smallness hypotheses. -/
theorem eventually_local_smallness_conditions_of_C1_bound
    {α : ℝ} {χ : ℝ → ℝ} (row : ScalesRow) (hrow : IsSignScaleRow row)
    {M C : ℝ} (hC : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop,
      ∀ (hQ0 : PredictionScaledForceDerivInput α χ row N (signB row N) 1)
        (hQ1 : PredictionScaledForceDerivInput α χ row N (signBPrime row N) 1),
        hQ0.C 1 ≤ M → hQ1.C 1 ≤ M →
        LocalSmallnessCore row N C (hQ0.C 1) (hQ1.C 1) := by
  filter_upwards [eventually_ge_atTop 1,
    eventually_local_smallness_bundle row hrow (M := M) hC]
    with N hN hb
  intro hQ0 hQ1 hQ0le hQ1le
  exact local_smallness_conditions_of_bundle hrow hN hC hQ0 hQ1 hQ0le hQ1le hb

/-- Concrete non-vacuity certificate: with `M = C = 1`, each sign row has
at least one `N ≥ 1` at which all eight smallness conditions (and hence the
local contraction factor `Kloc < 1`) hold. -/
theorem exists_local_smallness_bundle_concrete :
    (∃ N : ℕ, 1 ≤ N ∧ LocalSmallnessCore scalesRowSubcritical N 1 1 1) ∧
    (∃ N : ℕ, 1 ≤ N ∧ LocalSmallnessCore scalesRowCoulomb N 1 1 1) := by
  constructor
  · obtain ⟨N, hN, hb⟩ := ((eventually_ge_atTop (1 : ℕ)).and
      (eventually_local_smallness_bundle scalesRowSubcritical (Or.inl rfl)
        (M := 1) (C := 1) zero_le_one)).exists
    exact ⟨N, hN, hb⟩
  · obtain ⟨N, hN, hb⟩ := ((eventually_ge_atTop (1 : ℕ)).and
      (eventually_local_smallness_bundle scalesRowCoulomb (Or.inr rfl)
        (M := 1) (C := 1) zero_le_one)).exists
    exact ⟨N, hN, hb⟩

/-- **Explicit non-vacuity witness** at `α = 3/2`: an actual strong profile,
cutoff, measurable Vlasov flow, sign row and time satisfy the geometric
prerequisites, and the smallness bundle holds eventually for all `M, C ≥ 0`. -/
theorem exists_local_geometric_model :
    ∃ (α T : ℝ) (f : ℝ → Phase → ℝ) (χ : ℝ → ℝ)
      (flow : IndependentVlasovFlow α T f) (row : ScalesRow) (s : ℝ),
      IsRieszExponent α ∧ SmoothCutoff χ ∧ StrongProfile α T f ∧
      IsVlasovCharacteristicFamily α T f flow.Φ ∧
      IsSignScaleRow row ∧ (row.d : ℝ) < 1 ∧ (row.d : ℝ) ≤ 2 - α ∧
      s ∈ Set.Icc (0 : ℝ) T ∧ 0 ≤ T ∧
      ∀ M C : ℝ, 0 ≤ C → ∀ᶠ N : ℕ in atTop,
        LocalSmallnessCore row N C M M := by
  let α : ℝ := 3 / 2
  have hα : IsRieszExponent α := by norm_num [IsRieszExponent, α]
  have hα2 : α ≤ 2 := by norm_num [α]
  obtain ⟨T, f, hT, hf⟩ :=
    RieszChaos.I1.AlphaTwo.exists_strongProfile_closed α hα.1 hα2
  obtain ⟨Φ, hchar, hcont⟩ :=
    RieszChaos.ProofsB.exists_vlasovCharacteristicFamily_of_strongProfile hα hf
  let flow : IndependentVlasovFlow α T f := ⟨Φ, hchar, hcont.measurable⟩
  obtain ⟨χ, hχ⟩ := exists_smoothCutoff
  refine ⟨α, T, f, χ, flow, scalesRowSubcritical, 0, hα, hχ, hf, hchar, Or.inl rfl,
    by norm_num [scalesRowSubcritical],
    by norm_num [scalesRowSubcritical, α],
    ⟨le_rfl, hT.le⟩, hT.le, ?_⟩
  intro M C hC
  exact eventually_local_smallness_bundle scalesRowSubcritical (Or.inl rfl)
    (M := M) hC


end RieszChaos
