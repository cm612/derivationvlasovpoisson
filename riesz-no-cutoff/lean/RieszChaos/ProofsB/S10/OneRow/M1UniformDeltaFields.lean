module

public import RieszChaos.ProofsB.S10.OneRow.M1UniformRWbMoment
public import RieszChaos.ProofsB.S10.OneRow.M1UniformDeltaMoment
public import RieszChaos.ProofsB.S10.OneRow.M1MomentDefs

/-!
# Uniform-in-time discrepancy fields and `S10RowMomentInputsUniform`

Contains the uniform `L^1`/combined fields of `allRTailDeltaMean` and the
uniform moment bundle with all constants before the single eventual
threshold in `N`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal Topology

namespace RieszChaos.ProofsB.S10.M1

open RieszChaos
open RieszChaos.ProofsB
open RieszChaos.ProofsB.S10
open RieszChaos.ProofsB.S10.R1

/-- Uniform-in-time `L^1` bound (and integrability) of `allRTailDeltaMean`. -/
theorem allRTailDeltaMean_integrable_and_mean_le_uniform
    {α T : ℝ} {f : ℝ → Phase → ℝ} {flow : IndependentVlasovFlow α T f}
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f flow.Φ)
    (hα : IsRieszExponent α) :
    ∃ CΔ : ℝ, 0 ≤ CΔ ∧ ∀ᶠ N : ℕ in atTop,
      ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ i j : Fin N,
        Integrable (allRTailDeltaMean (T := T) (f := f) α s N i j)
          (productLaw f s N) ∧
        (∫ Z, allRTailDeltaMean (T := T) (f := f) α s N i j Z
            ∂(productLaw f s N)) ≤ CΔ := by
  classical
  obtain ⟨CK, hCK0, hCK_uniform⟩ :=
    Kforce_pair_L1_le_uniform (T := T) (f := f) (flow := flow) hbase hframe hα
  obtain ⟨Cfield, hCfield0, hfield⟩ :=
    RieszChaos.ProofsB.indd_field_bound_uniform (Φ := flow.Φ) hα hbase hframe
  refine ⟨CK + Cfield, by positivity, ?_⟩
  filter_upwards [hCK_uniform, eventually_ge_atTop (1 : ℕ)] with N hCK_N hN
  intro s hs i j
  have hsprof : s ∈ profileTimeInterval T := profileTimeInterval_subset hs
  have hCK : ∀ a b : Fin N, a ≠ b →
      ∫⁻ Z : Config N, ENNReal.ofReal (Kforce α (Z a) (Z b))
          ∂(productLaw f s N) ≤ ENNReal.ofReal CK :=
    fun a b hab => hCK_N s hs a b hab
  have hfield_s : ∀ x : Pos, ‖rieszField α f s x‖ ≤ Cfield := hfield s hsprof
  let μ := productLaw f s N
  let I := predictionIndexSet i j
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hN)
  haveI hprob : IsProbabilityMeasure μ := by
    haveI : IsProbabilityMeasure (oneParticleMeasure (f s)) :=
      hbase.isProbabilityMeasure_vlasovMeasure hframe (profileTimeInterval_subset hs)
    exact isProbabilityMeasure_productLaw (f := f) (t := s) (N := N) inferInstance
  have hmeas_delta : ∀ k : Fin N, Measurable (fun Z : Config N =>
      ‖predictionDelta α f s N Z k‖) := fun k =>
    measurable_predictionDelta_norm hbase hs N k
  have hmeas_K1 : ∀ a b : Fin N, Measurable (fun Z : Config N =>
      ENNReal.ofReal (Kforce α (Z a) (Z b))) := by
    intro a b
    exact (measurable_config_Kforce_real α a b).ennreal_ofReal
  -- per-`k` `L^1` bound
  have hk_bound : ∀ k : Fin N,
      ∫⁻ Z : Config N, ENNReal.ofReal (‖predictionDelta α f s N Z k‖) ∂μ ≤
        ENNReal.ofReal (CK + Cfield) := by
    intro k
    have hDelta_le : ∀ Z : Config N, ‖predictionDelta α f s N Z k‖ ≤
        (1 / (N : ℝ)) * ∑ j ∈ Finset.univ.erase k, Kforce α (Z k) (Z j) + Cfield :=
      fun Z => predictionDelta_norm_le (α := α) (f := f) (s := s) hN Z k hfield_s
    have hSnn : ∀ Z : Config N, 0 ≤
        (1 / (N : ℝ)) * ∑ j ∈ Finset.univ.erase k, Kforce α (Z k) (Z j) := by
      intro Z
      refine mul_nonneg (by positivity) ?_
      exact Finset.sum_nonneg fun j _ => Kforce_nonneg α _ _
    have hsum_meas : Measurable (fun Z : Config N =>
        ∑ j ∈ Finset.univ.erase k,
          ENNReal.ofReal (Kforce α (Z k) (Z j))) :=
      Finset.measurable_sum _ fun j _ => hmeas_K1 k j
    have hS_int :
        ∫⁻ Z : Config N, ENNReal.ofReal
          ((1 / (N : ℝ)) * ∑ j ∈ Finset.univ.erase k,
            Kforce α (Z k) (Z j)) ∂μ ≤ ENNReal.ofReal CK := by
      have hEq : (fun Z : Config N => ENNReal.ofReal
            ((1 / (N : ℝ)) * ∑ j ∈ Finset.univ.erase k,
              Kforce α (Z k) (Z j))) =
          fun Z => ENNReal.ofReal ((1 / (N : ℝ))) *
            ∑ j ∈ Finset.univ.erase k,
              ENNReal.ofReal (Kforce α (Z k) (Z j)) := by
        funext Z
        rw [ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_sum_of_nonneg (fun j _ => Kforce_nonneg α _ _)]
      have hpair_sum : ∫⁻ Z : Config N, ENNReal.ofReal
            (∑ j ∈ Finset.univ.erase k, Kforce α (Z k) (Z j)) ∂μ ≤
          ENNReal.ofReal ((N : ℝ) * CK) := by
        have hEq2 : (fun Z : Config N => ENNReal.ofReal
              (∑ j ∈ Finset.univ.erase k, Kforce α (Z k) (Z j))) =
            fun Z => ∑ j ∈ Finset.univ.erase k,
              ENNReal.ofReal (Kforce α (Z k) (Z j)) := by
          funext Z
          exact ENNReal.ofReal_sum_of_nonneg (fun j _ => Kforce_nonneg α _ _)
        rw [hEq2, lintegral_finsetSum _ (fun j _ => hmeas_K1 k j)]
        calc ∑ j ∈ Finset.univ.erase k, ∫⁻ Z : Config N,
              ENNReal.ofReal (Kforce α (Z k) (Z j)) ∂μ
            ≤ ∑ _j ∈ Finset.univ.erase k, ENNReal.ofReal CK := by
              refine Finset.sum_le_sum fun j hj => ?_
              exact hCK k j (Finset.mem_erase.mp hj).1.symm
          _ = ENNReal.ofReal (((Finset.univ.erase k).card : ℝ) * CK) := by
              rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
                ← ENNReal.ofReal_mul (by positivity)]
          _ ≤ ENNReal.ofReal ((N : ℝ) * CK) := by
              refine ENNReal.ofReal_le_ofReal ?_
              have hcard : ((Finset.univ.erase k).card : ℝ) ≤ (N : ℝ) := by
                have h1 := Finset.card_le_univ (Finset.univ.erase k)
                have h2 : ((Finset.univ.erase k).card : ℝ) ≤
                    ((Finset.univ : Finset (Fin N)).card : ℝ) := by
                  exact_mod_cast h1
                simpa using h2
              exact mul_le_mul_of_nonneg_right hcard hCK0
      calc ∫⁻ Z : Config N, ENNReal.ofReal
            ((1 / (N : ℝ)) * ∑ j ∈ Finset.univ.erase k,
              Kforce α (Z k) (Z j)) ∂μ
          = ENNReal.ofReal ((1 / (N : ℝ))) *
              ∫⁻ Z : Config N, ∑ j ∈ Finset.univ.erase k,
                ENNReal.ofReal (Kforce α (Z k) (Z j)) ∂μ := by
            rw [hEq]
            exact lintegral_const_mul _ hsum_meas
        _ = ENNReal.ofReal ((1 / (N : ℝ))) *
              ∫⁻ Z : Config N, ENNReal.ofReal
                (∑ j ∈ Finset.univ.erase k, Kforce α (Z k) (Z j)) ∂μ := by
            congr 1
            exact lintegral_congr fun Z =>
              (ENNReal.ofReal_sum_of_nonneg (fun j _ => Kforce_nonneg α _ _)).symm
        _ ≤ ENNReal.ofReal ((1 / (N : ℝ))) * ENNReal.ofReal ((N : ℝ) * CK) :=
            mul_le_mul_of_nonneg_left hpair_sum zero_le
        _ = ENNReal.ofReal CK := by
            rw [← ENNReal.ofReal_mul (by positivity)]
            congr 1
            field_simp
    calc ∫⁻ Z : Config N, ENNReal.ofReal (‖predictionDelta α f s N Z k‖) ∂μ
        ≤ ∫⁻ Z : Config N, ENNReal.ofReal
            ((1 / (N : ℝ)) * ∑ j ∈ Finset.univ.erase k, Kforce α (Z k) (Z j) +
              Cfield) ∂μ := by
          refine lintegral_mono fun Z => ENNReal.ofReal_le_ofReal (hDelta_le Z)
      _ = ∫⁻ Z : Config N, (ENNReal.ofReal
            ((1 / (N : ℝ)) * ∑ j ∈ Finset.univ.erase k, Kforce α (Z k) (Z j)) +
              ENNReal.ofReal Cfield) ∂μ := by
          congr 1
          funext Z
          exact ENNReal.ofReal_add (hSnn Z) hCfield0
      _ = ∫⁻ Z : Config N, ENNReal.ofReal
            ((1 / (N : ℝ)) * ∑ j ∈ Finset.univ.erase k, Kforce α (Z k) (Z j)) ∂μ +
            ∫⁻ Z : Config N, ENNReal.ofReal Cfield ∂μ := by
          exact lintegral_add_left
            (by
              have hEq : (fun Z : Config N => ENNReal.ofReal
                  ((1 / (N : ℝ)) * ∑ j ∈ Finset.univ.erase k,
                    Kforce α (Z k) (Z j))) =
                  fun Z => ENNReal.ofReal ((1 / (N : ℝ))) *
                    ∑ j ∈ Finset.univ.erase k,
                      ENNReal.ofReal (Kforce α (Z k) (Z j)) := by
                funext Z
                rw [ENNReal.ofReal_mul (by positivity),
                  ENNReal.ofReal_sum_of_nonneg (fun j _ => Kforce_nonneg α _ _)]
              rw [hEq]
              exact measurable_const.mul hsum_meas)
            _
      _ ≤ ENNReal.ofReal CK + ENNReal.ofReal Cfield := by
          refine add_le_add hS_int (le_of_eq ?_)
          simp [lintegral_const]
      _ = ENNReal.ofReal (CK + Cfield) := by
          rw [ENNReal.ofReal_add hCK0 hCfield0]
  -- average over `k ∈ I`
  have hcardI : (I.card : ℝ) ≤ (N : ℝ) := by
    have := Finset.card_le_univ I
    simpa using (Nat.cast_le.mpr this :
      (I.card : ℝ) ≤ ((Finset.univ : Finset (Fin N)).card : ℝ))
  have hmean_lin :
      ∫⁻ Z : Config N,
        ENNReal.ofReal (allRTailDeltaMean (T := T) (f := f) α s N i j Z) ∂μ ≤
        ENNReal.ofReal (CK + Cfield) := by
    have hEq : (fun Z : Config N => ENNReal.ofReal
          (allRTailDeltaMean (T := T) (f := f) α s N i j Z)) =
        fun Z => ENNReal.ofReal ((1 / (N : ℝ))) *
          ∑ k ∈ I, ENNReal.ofReal (‖predictionDelta α f s N Z k‖) := by
      funext Z
      unfold allRTailDeltaMean predictionRowMean
      rw [ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_sum_of_nonneg (fun k _ => norm_nonneg _)]
    have hsum_meas : Measurable (fun Z : Config N =>
        ∑ k ∈ I, ENNReal.ofReal (‖predictionDelta α f s N Z k‖)) :=
      Finset.measurable_sum I fun k _ => (hmeas_delta k).ennreal_ofReal
    rw [hEq]
    calc ∫⁻ Z : Config N, ENNReal.ofReal ((1 / (N : ℝ))) *
          ∑ k ∈ I, ENNReal.ofReal (‖predictionDelta α f s N Z k‖) ∂μ
        = ENNReal.ofReal ((1 / (N : ℝ))) *
            ∫⁻ Z : Config N, ∑ k ∈ I,
              ENNReal.ofReal (‖predictionDelta α f s N Z k‖) ∂μ := by
          exact lintegral_const_mul _ hsum_meas
      _ = ENNReal.ofReal ((1 / (N : ℝ))) *
            ∑ k ∈ I, ∫⁻ Z : Config N,
              ENNReal.ofReal (‖predictionDelta α f s N Z k‖) ∂μ := by
          rw [lintegral_finsetSum I (fun k _ => (hmeas_delta k).ennreal_ofReal)]
      _ ≤ ENNReal.ofReal ((1 / (N : ℝ))) *
            ENNReal.ofReal ((I.card : ℝ) * (CK + Cfield)) := by
          refine mul_le_mul_of_nonneg_left ?_ zero_le
          calc ∑ k ∈ I, ∫⁻ Z : Config N,
                ENNReal.ofReal (‖predictionDelta α f s N Z k‖) ∂μ
              ≤ ∑ _k ∈ I, ENNReal.ofReal (CK + Cfield) :=
                Finset.sum_le_sum fun k _ => hk_bound k
            _ = ENNReal.ofReal ((I.card : ℝ) * (CK + Cfield)) := by
                rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
                  ← ENNReal.ofReal_mul (by positivity)]
      _ = ENNReal.ofReal ((1 / (N : ℝ)) * ((I.card : ℝ) * (CK + Cfield))) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
      _ ≤ ENNReal.ofReal (CK + Cfield) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hcard_inv : (1 / (N : ℝ)) * (I.card : ℝ) ≤ 1 := by
            rw [one_div, inv_mul_le_iff₀ hNpos]
            simpa using hcardI
          nlinarith [hcard_inv, hCK0, hCfield0]
  -- integrability and Bochner integral
  have hmeas_mean : Measurable (fun Z : Config N =>
      allRTailDeltaMean (T := T) (f := f) α s N i j Z) :=
    measurable_allRTailDeltaMean hbase hs N i j
  have hnn_mean : ∀ Z, 0 ≤ allRTailDeltaMean (T := T) (f := f) α s N i j Z := by
    intro Z
    unfold allRTailDeltaMean predictionRowMean
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ => norm_nonneg _)
  have hfin : HasFiniteIntegral (allRTailDeltaMean (T := T) (f := f) α s N i j) μ := by
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hnn_mean)]
    exact lt_of_le_of_lt hmean_lin ENNReal.ofReal_lt_top
  refine ⟨⟨hmeas_mean.aestronglyMeasurable, hfin⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hnn_mean)
    hmeas_mean.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hmean_lin

/-- Combined uniform-in-time `Integrable`, `MemLp`, `L^{4/3}` moment and
`L^1` mean bound of `allRTailDeltaMean`. -/
theorem allRTailDeltaMean_fields_uniform
    {α T : ℝ} {f : ℝ → Phase → ℝ} {flow : IndependentVlasovFlow α T f}
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f flow.Φ)
    (hα : IsRieszExponent α) (hα2 : α ≤ 2) :
    ∃ Cm CΔ : ℝ, 0 ≤ Cm ∧ 0 ≤ CΔ ∧ ∀ᶠ N : ℕ in atTop,
      ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ i j : Fin N,
        Integrable (allRTailDeltaMean (T := T) (f := f) α s N i j)
          (productLaw f s N) ∧
        MemLp (allRTailDeltaMean (T := T) (f := f) α s N i j)
          (ENNReal.ofReal (4 / 3 : ℝ)) (productLaw f s N) ∧
        (∫ Z, (allRTailDeltaMean (T := T) (f := f) α s N i j Z) ^ (4 / 3 : ℝ)
            ∂(productLaw f s N)) ≤ Cm ∧
        (∫ Z, allRTailDeltaMean (T := T) (f := f) α s N i j Z
            ∂(productLaw f s N)) ≤ CΔ := by
  obtain ⟨Cd, hCd0, hCd⟩ :=
    allRTailDeltaMean_rpow43_lintegral_le_uniform (T := T) (f := f) (flow := flow)
      hbase hframe hα hα2
  obtain ⟨CΔ, hCΔ0, hCΔ⟩ :=
    allRTailDeltaMean_integrable_and_mean_le_uniform (T := T) (f := f) (flow := flow)
      hbase hframe hα
  refine ⟨Cd, CΔ, hCd0, hCΔ0, ?_⟩
  filter_upwards [hCd, hCΔ] with N hCdN hCΔN
  intro s hs i j
  have hmeas : Measurable (fun Z : Config N =>
      allRTailDeltaMean (T := T) (f := f) α s N i j Z) :=
    measurable_allRTailDeltaMean hbase hs N i j
  have hnn : ∀ Z, 0 ≤ allRTailDeltaMean (T := T) (f := f) α s N i j Z := by
    intro Z
    unfold allRTailDeltaMean predictionRowMean
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ => norm_nonneg _)
  have hmemLp : MemLp (allRTailDeltaMean (T := T) (f := f) α s N i j)
      (ENNReal.ofReal (4 / 3 : ℝ)) (productLaw f s N) :=
    memLp_of_lintegral_rpow_le (by norm_num : (0 : ℝ) < 4 / 3) hmeas hnn
      (hCdN s hs i j)
  have hmoment : (∫ Z, (allRTailDeltaMean (T := T) (f := f) α s N i j Z) ^
        (4 / 3 : ℝ) ∂(productLaw f s N)) ≤ Cd :=
    integral_rpow_le_of_lintegral (by norm_num : (0 : ℝ) < 4 / 3) hmeas hnn hCd0
      (hCdN s hs i j)
  have hint := hCΔN s hs i j
  exact ⟨hint.1, hmemLp, hmoment, hint.2⟩

/-- Uniform-in-`s` version of `S10RowMomentInputs`: one eventual threshold
in `N` serves every `s ∈ [0,T]` and every ordered distinct pair. -/
def S10RowMomentInputsUniform (α T : ℝ) (f : ℝ → Phase → ℝ) (χ : ℝ → ℝ)
    (row : ScalesRow) (flow : IndependentVlasovFlow α T f) (n : ℕ)
    (η : ℝ) : Prop :=
  ∃ p : ℝ, 1 < p ∧ ∃ Cm : ℝ, 0 ≤ Cm ∧ ∃ CΔ : ℝ, ∃ KΔ : ℝ,
    0 ≤ CΔ ∧ KΔ - 100 < η - 1 ∧
    (predictionA1 row + predictionKappa +
      (-predictionA0 row + predictionKappa) * ((n : ℝ) - 1) < -100) ∧
    (∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ i j : Fin N, i ≠ j →
      (MemLp (allRWbMean α χ row N flow s i j)
          (ENNReal.ofReal p) (productLaw f s N) ∧
        (∫ Z, (allRWbMean α χ row N flow s i j Z) ^ p
            ∂(productLaw f s N)) ≤ Cm) ∧
      (Integrable (allRTailDeltaMean (T := T) (f := f) α s N i j)
          (productLaw f s N) ∧
        MemLp (allRTailDeltaMean (T := T) (f := f) α s N i j)
          (ENNReal.ofReal p) (productLaw f s N) ∧
        (∫ Z, (allRTailDeltaMean (T := T) (f := f) α s N i j Z) ^ p
            ∂(productLaw f s N)) ≤ Cm ∧
        (∫ Z, allRTailDeltaMean (T := T) (f := f) α s N i j Z
            ∂(productLaw f s N)) ≤ CΔ * (N : ℝ) ^ KΔ))

/-- `S10RowMomentInputsUniform` holds at `p = 4 / 3`, `KΔ = 0` from the
uniform moment estimates and the scalar tail-exponent condition. -/
theorem s10RowMomentInputs_uniform_of_moments
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {η : ℝ}
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f flow.Φ)
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    (hα : IsRieszExponent α) (hα2 : α ≤ 2)
    (hη : 0 < η)
    (hTailExp : predictionA1 row + predictionKappa +
      (-predictionA0 row + predictionKappa) * ((n : ℝ) - 1) < -100) :
    S10RowMomentInputsUniform α T f χ row flow n η := by
  classical
  obtain ⟨Cw, hCw0, hWb⟩ :=
    allRWbMean_moment_rpow43_uniform (T := T) (f := f) (flow := flow)
      hbase hframe hχ hrow hα hα2
  obtain ⟨Cmd, CΔ, hCmd0, hCΔ0, hΔ⟩ :=
    allRTailDeltaMean_fields_uniform (T := T) (f := f) (flow := flow)
      hbase hframe hα hα2
  let Cm : ℝ := max Cw Cmd
  have hCm0 : 0 ≤ Cm := le_max_of_le_left hCw0
  have hWb_le : Cw ≤ Cm := le_max_left _ _
  have hΔ_le : Cmd ≤ Cm := le_max_right _ _
  refine ⟨4 / 3, by norm_num, Cm, hCm0, CΔ, 0, hCΔ0, by linarith, hTailExp, ?_⟩
  filter_upwards [hWb, hΔ] with N hWbN hΔN
  intro s hs i j _hij
  have hW := hWbN s hs i j
  have hD := hΔN s hs i j
  refine ⟨⟨hW.1, le_trans hW.2 hWb_le⟩, ?_⟩
  exact ⟨hD.1, hD.2.1, le_trans hD.2.2.1 hΔ_le, by simpa using hD.2.2.2⟩

/-- Fixed-time `S10RowMomentInputs` recovered from the uniform version. -/
theorem S10RowMomentInputs.of_uniform
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s η : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) T)
    (h : S10RowMomentInputsUniform α T f χ row flow n η) :
    S10RowMomentInputs α T f χ row flow n s η := by
  obtain ⟨p, hp1, Cm, hCm, CΔ, KΔ, hCΔ, hKΔ, hTail, hN⟩ := h
  refine ⟨p, hp1, Cm, hCm, CΔ, KΔ, hCΔ, hKΔ, hTail, ?_, ?_⟩
  · filter_upwards [hN] with N hN
    intro i j hij
    exact (hN s hs i j hij).1
  · filter_upwards [hN] with N hN
    intro i j hij
    exact (hN s hs i j hij).2

end RieszChaos.ProofsB.S10.M1
