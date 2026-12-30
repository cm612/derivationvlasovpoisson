module

public import RieszChaos.ProofsB.S11.Fields.M3LT

/-!
# m3 S11 integrability: uniform LT domination consequences
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology InnerProductSpace

namespace RieszChaos.ProofsB.S11

open RieszChaos
open RieszChaos.ProofsB.S10


lemma m3_integrable_LT_of_uniform
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ}
    (hbase : BaseProfile α T f) (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    (hα : IsRieszExponent α) (hd : (row.d : ℝ) ≤ 2 - α)
    (hs : s ∈ Set.Icc (0 : ℝ) T)
    (hmeasJoint : ∀ᶠ N : ℕ in atTop, ∀ (i j : Fin N), i ≠ j →
      Measurable (fun p : Config N × ℝ =>
        (1 - m3_transEtaExt χ row N p.2 * switchCij χ row N i j p.1) *
          |predictionLT α T f χ row flow n s N i j p.2 p.1|))
    (hvarMajor : ∀ᶠ N : ℕ in atTop, ∀ (i j : Fin N), i ≠ j →
      ∃ V : Config N → ℝ, Integrable V (productLaw f s N) ∧ (∀ Z, 0 ≤ V Z) ∧
        ∀ u ∈ Set.Ioc (0 : ℝ) (signH row N), ∀ Z : Config N,
          variationSize (testedVariation α χ row flow.Φ n s N i j i n u Z) u +
            variationSize (testedVariation α χ row flow.Φ n s N i j j n u Z) u ≤ V Z) :
    ∀ᶠ N : ℕ in atTop, ∀ (i j : Fin N), i ≠ j →
      ∀ u ∈ Set.Ioc (0 : ℝ) (signH row N),
        Integrable (fun Z : Config N =>
          (1 - transEta χ row N u * switchCij χ row N i j Z) *
            |predictionLT α T f χ row flow n s N i j u Z|) (productLaw f s N) := by
  obtain ⟨Cdet, hCdet0, hdet_ev⟩ := eventually_det_bound hbase hχ hrow hα hd hs
  filter_upwards [hmeasJoint, hvarMajor, hdet_ev, eventually_ge_atTop (1 : ℕ)]
    with N hmeasN hvarN hdetN hN
  intro i j hij u hu
  have hApos : 0 < signA row N := lengthScale_pos (row.a : ℝ) hN
  let c1 : ℝ := (signA row N) ^ (-3 + (row.d : ℝ))
  let c2 : ℝ := (signA row N) ^ (-2 + (row.d : ℝ))
  have hc10 : 0 ≤ c1 := Real.rpow_nonneg hApos.le _
  have hc20 : 0 ≤ c2 := Real.rpow_nonneg hApos.le _
  let M : ℝ := signH row N * c1 + c2
  have hH0 : 0 ≤ signH row N := (signH_pos'' row hN).le
  have hM0 : 0 ≤ M := add_nonneg (mul_nonneg hH0 hc10) hc20
  let K : ℝ := Cdet * M
  have hK0 : 0 ≤ K := mul_nonneg hCdet0 hM0
  obtain ⟨V, hVint, hV0, hVbd⟩ := hvarN i j hij
  have hFextMeas : Measurable (fun Z : Config N =>
      (1 - m3_transEtaExt χ row N u * switchCij χ row N i j Z) *
        |predictionLT α T f χ row flow n s N i j u Z|) :=
    (hmeasN i j hij).comp (measurable_id.prodMk measurable_const)
  have hEq : (fun Z : Config N =>
      (1 - transEta χ row N u * switchCij χ row N i j Z) *
        |predictionLT α T f χ row flow n s N i j u Z|) =
      fun Z : Config N =>
        (1 - m3_transEtaExt χ row N u * switchCij χ row N i j Z) *
          |predictionLT α T f χ row flow n s N i j u Z| := by
    funext Z
    rw [m3_transEtaExt_eq hχ row hN hu.1.le]
  have hdom : Integrable (fun Z : Config N => K * V Z) (productLaw f s N) :=
    hVint.const_mul K
  refine hdom.mono' ?_ ?_
  · rw [hEq]
    exact hFextMeas.aestronglyMeasurable
  · filter_upwards with Z
    have hEt := m3_transEtaExt_eq hχ row hN hu.1.le
    have hcut := m3_oneMinus_mem_Icc (χ := χ) hχ row hN hu.1.le i j Z
    have hdet := hdetN i j hij u hu Z
    have hD0 : 0 ≤ derivFactor row N u
        (predRelPos χ row flow n s N i j u Z) :=
      m3_derivFactor_nonneg row hN hu.1.le _
    have hDle : derivFactor row N u (predRelPos χ row flow n s N i j u Z) ≤
        u * c1 + c2 := m2_derivFactor_le hrow hN hu.1.le _
    have hDM : derivFactor row N u (predRelPos χ row flow n s N i j u Z) ≤ M := by
      dsimp [M]
      calc derivFactor row N u (predRelPos χ row flow n s N i j u Z)
          ≤ u * c1 + c2 := hDle
        _ ≤ signH row N * c1 + c2 := by
            have := mul_le_mul_of_nonneg_right hu.2 hc10
            linarith
        _ = signH row N * c1 + c2 := rfl
    have hVsum0 : 0 ≤ variationSize (testedVariation α χ row flow.Φ n s N i j i n u Z) u +
        variationSize (testedVariation α χ row flow.Φ n s N i j j n u Z) u :=
      add_nonneg (m3_variationSize_nonneg _ hu.1.le)
        (m3_variationSize_nonneg _ hu.1.le)
    have hVsum_le := hVbd u hu Z
    have hcutD : (1 - transEta χ row N u * switchCij χ row N i j Z) *
        derivFactor row N u (predRelPos χ row flow n s N i j u Z) ≤ M := by
      have h := mul_le_mul hcut.2 hDM hD0 zero_le_one
      simpa using h
    have hLTnn : 0 ≤ (1 - transEta χ row N u * switchCij χ row N i j Z) *
        |predictionLT α T f χ row flow n s N i j u Z| :=
      mul_nonneg hcut.1 (abs_nonneg _)
    rw [Real.norm_eq_abs, abs_of_nonneg hLTnn]
    calc (1 - transEta χ row N u * switchCij χ row N i j Z) *
          |predictionLT α T f χ row flow n s N i j u Z|
        ≤ Cdet * (1 - transEta χ row N u * switchCij χ row N i j Z) *
            derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
            (variationSize (testedVariation α χ row flow.Φ n s N i j i n u Z) u +
              variationSize (testedVariation α χ row flow.Φ n s N i j j n u Z) u) := hdet
      _ = Cdet * (((1 - transEta χ row N u * switchCij χ row N i j Z) *
            derivFactor row N u (predRelPos χ row flow n s N i j u Z)) *
            (variationSize (testedVariation α χ row flow.Φ n s N i j i n u Z) u +
              variationSize (testedVariation α χ row flow.Φ n s N i j j n u Z) u)) := by ring
      _ ≤ Cdet * (M * (variationSize (testedVariation α χ row flow.Φ n s N i j i n u Z) u +
              variationSize (testedVariation α χ row flow.Φ n s N i j j n u Z) u)) := by
          refine mul_le_mul_of_nonneg_left ?_ hCdet0
          exact mul_le_mul_of_nonneg_right hcutD hVsum0
      _ ≤ Cdet * (M * V Z) := by
          refine mul_le_mul_of_nonneg_left ?_ hCdet0
          exact mul_le_mul_of_nonneg_left hVsum_le hM0
      _ = K * V Z := by dsimp [K]; ring

lemma m3_integrable_LT_proved_of_uniform
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ}
    (hbase : BaseProfile α T f) (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    (hα : IsRieszExponent α) (hd : (row.d : ℝ) ≤ 2 - α)
    (hs : s ∈ Set.Icc (0 : ℝ) T)
    (hmeasJoint : ∀ᶠ N : ℕ in atTop, ∀ (i j : Fin N), i ≠ j →
      Measurable (fun p : Config N × ℝ =>
        (1 - m3_transEtaExt χ row N p.2 * switchCij χ row N i j p.1) *
          |predictionLT α T f χ row flow n s N i j p.2 p.1|))
    (hvarMajor : ∀ᶠ N : ℕ in atTop, ∀ (i j : Fin N), i ≠ j →
      ∃ V : Config N → ℝ, Integrable V (productLaw f s N) ∧ (∀ Z, 0 ≤ V Z) ∧
        ∀ u ∈ Set.Ioc (0 : ℝ) (signH row N), ∀ Z : Config N,
          variationSize (testedVariation α χ row flow.Φ n s N i j i n u Z) u +
            variationSize (testedVariation α χ row flow.Φ n s N i j j n u Z) u ≤ V Z)
    (hzero : ∀ᶠ N : ℕ in atTop, ∀ (i j : Fin N), i ≠ j →
      Integrable (fun Z : Config N =>
        (1 - transEta χ row N 0 * switchCij χ row N i j Z) *
          |predictionLT α T f χ row flow n s N i j 0 Z|) (productLaw f s N)) :
    ∀ᶠ N : ℕ in atTop, ∀ (i j : Fin N), i ≠ j →
      ∀ u ∈ Set.Icc (0 : ℝ) (signH row N),
        Integrable (fun Z : Config N =>
          (1 - transEta χ row N u * switchCij χ row N i j Z) *
            |predictionLT α T f χ row flow n s N i j u Z|) (productLaw f s N) := by
  filter_upwards [m3_integrable_LT_of_uniform hbase hχ hrow hα hd hs hmeasJoint hvarMajor,
    hzero] with N hIoc hZ
  intro i j hij u hu
  rcases eq_or_lt_of_le hu.1 with h0 | hpos
  · have hu0 : u = 0 := h0.symm
    subst hu0
    exact hZ i j hij
  · exact hIoc i j hij u ⟨hpos, hu.2⟩


lemma m3_measurable_LT_cutoff_joint_of_LT
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ}
    (hχ : SmoothCutoff χ) (hN : 1 ≤ N) (i j : Fin N)
    (hLT : Measurable (fun p : Config N × ℝ =>
      |predictionLT α T f χ row flow n s N i j p.2 p.1|)) :
    Measurable (fun p : Config N × ℝ =>
      (1 - m3_transEtaExt χ row N p.2 * switchCij χ row N i j p.1) *
        |predictionLT α T f χ row flow n s N i j p.2 p.1|) := by
  have hcut : Measurable (fun p : Config N × ℝ =>
      1 - m3_transEtaExt χ row N p.2 * switchCij χ row N i j p.1) :=
    measurable_const.sub
      (((m3_measurable_transEtaExt hχ row N).comp measurable_snd).mul
        ((m3_measurable_switchCij hχ row hN i j).comp measurable_fst))
  exact hcut.mul hLT

/-- Both LT integrability fields follow from the three explicit analytic
inputs: joint measurability of `predictionLT`, an integrable uniform
majorant for the sum of the two tested-variation sizes on `(0, h]`, and the
single endpoint `u = 0`. -/
theorem m3_LT_fields_of_inputs
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ}
    (hbase : BaseProfile α T f) (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    (hα : IsRieszExponent α) (hd : (row.d : ℝ) ≤ 2 - α)
    (hs : s ∈ Set.Icc (0 : ℝ) T)
    (hLTmeas : ∀ᶠ N : ℕ in atTop, ∀ (i j : Fin N), i ≠ j →
      Measurable (fun p : Config N × ℝ =>
        |predictionLT α T f χ row flow n s N i j p.2 p.1|))
    (hvarMajor : ∀ᶠ N : ℕ in atTop, ∀ (i j : Fin N), i ≠ j →
      ∃ V : Config N → ℝ, Integrable V (productLaw f s N) ∧ (∀ Z, 0 ≤ V Z) ∧
        ∀ u ∈ Set.Ioc (0 : ℝ) (signH row N), ∀ Z : Config N,
          variationSize (testedVariation α χ row flow.Φ n s N i j i n u Z) u +
            variationSize (testedVariation α χ row flow.Φ n s N i j j n u Z) u ≤ V Z)
    (hzero : ∀ᶠ N : ℕ in atTop, ∀ (i j : Fin N), i ≠ j →
      Integrable (fun Z : Config N =>
        (1 - transEta χ row N 0 * switchCij χ row N i j Z) *
          |predictionLT α T f χ row flow n s N i j 0 Z|) (productLaw f s N)) :
    (∀ᶠ N : ℕ in atTop, ∀ (i j : Fin N), i ≠ j →
      ∀ u ∈ Set.Icc (0 : ℝ) (signH row N),
        Integrable (fun Z : Config N =>
          (1 - transEta χ row N u * switchCij χ row N i j Z) *
            |predictionLT α T f χ row flow n s N i j u Z|) (productLaw f s N)) ∧
    (∀ᶠ N : ℕ in atTop, ∀ (i j : Fin N), i ≠ j →
      IntervalIntegrable (fun u : ℝ =>
          ∫ Z : Config N,
            (1 - transEta χ row N u * switchCij χ row N i j Z) *
              |predictionLT α T f χ row flow n s N i j u Z|
            ∂(productLaw f s N)) volume 0 (signH row N) ∧
      IntervalIntegrable (fun u : ℝ =>
          ∫ Z : Config N,
            goodInd α T f χ flow s N Z *
              ((1 - transEta χ row N u * switchCij χ row N i j Z) *
                |predictionLT α T f χ row flow n s N i j u Z|)
            ∂(productLaw f s N)) volume 0 (signH row N) ∧
      IntervalIntegrable (fun u : ℝ =>
          ∫ Z : Config N,
            (1 - goodInd α T f χ flow s N Z) *
              ((1 - transEta χ row N u * switchCij χ row N i j Z) *
                |predictionLT α T f χ row flow n s N i j u Z|)
            ∂(productLaw f s N)) volume 0 (signH row N)) := by
  have hmeasJoint : ∀ᶠ N : ℕ in atTop, ∀ (i j : Fin N), i ≠ j →
      Measurable (fun p : Config N × ℝ =>
        (1 - m3_transEtaExt χ row N p.2 * switchCij χ row N i j p.1) *
          |predictionLT α T f χ row flow n s N i j p.2 p.1|) := by
    filter_upwards [hLTmeas, eventually_ge_atTop (1 : ℕ)] with N hLN hN
    intro i j hij
    exact m3_measurable_LT_cutoff_joint_of_LT (n := n) (s := s)
      hχ hN i j (hLN i j hij)
  refine ⟨?_, ?_⟩
  · exact m3_integrable_LT_proved_of_uniform hbase hχ hrow hα hd hs
      hmeasJoint hvarMajor hzero
  · exact m3_interval_integrable_LT_of_uniform hbase hχ hrow hα hd hs
      hmeasJoint hvarMajor

end RieszChaos.ProofsB.S11
