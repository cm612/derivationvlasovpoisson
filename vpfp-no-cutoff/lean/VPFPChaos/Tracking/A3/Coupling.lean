module

public import VPFPChaos.Tracking.A3.MaximalStrong
public import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# A3 support: Hölder and coupling-cost inequality

This file proves the deterministic coupling/Hölder inequality used in block A3: if
`|F x - F y| ≤ C |x - y| (G x + G y)` and `π` is a coupling of `η` and `η'`, then the
difference of the `F`-integrals against `η` and `η'` is bounded by `C` times the
`L^p(π)` coupling cost of `|x-y|` and the `L^{p'}` norm of `G`.  With density bounds
`η, η' ≤ M • volume`, the `η`/`η'` norms of `G` reduce to the Lebesgue `L^{p'}` norm.
-/

@[expose] public section

noncomputable section

namespace VPFPChaos.Tracking.A3

open CoulombCutoff MeasureTheory Set Metric
open scoped NNReal ENNReal Pointwise Topology

/-- Integrability of a bounded measurable function against a probability measure. -/
lemma trkA3_integrable_of_bounded {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {F : α → ℝ} (hF : Measurable F) {b : ℝ} (hb : 0 ≤ b)
    (hFb : ∀ x, |F x| ≤ b) : Integrable F μ := by
  refine Integrable.mono' (g := fun _ => b) (integrable_const b) hF.aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall fun x => by
    simpa [Real.norm_eq_abs] using hFb x

/-- Pure coupling/Hölder estimate: the oscillation bound `|F x - F y| ≤ C|x-y|(G x + G y)`
implies a coupling-cost bound for the difference of integrals. -/
theorem trkA3_coupling_holder
    {π : Measure (Pos × Pos)} {η η' : Measure Pos}
    [IsProbabilityMeasure π] [IsProbabilityMeasure η] [IsProbabilityMeasure η']
    (hπfst : π.map Prod.fst = η) (hπsnd : π.map Prod.snd = η')
    {F : Pos → ℝ} (hFmeas : Measurable F) {b : ℝ} (hb : 0 ≤ b) (hFb : ∀ x, |F x| ≤ b)
    {G : Pos → ℝ≥0∞} (hGmeas : Measurable G)
    {p C : ℝ} (hp : 1 < p) (hC : 0 ≤ C)
    (hosc : ∀ x y, ENNReal.ofReal |F x - F y| ≤
      ENNReal.ofReal C * ENNReal.ofReal ‖x - y‖ * (G x + G y)) :
    ENNReal.ofReal |(∫ x, F x ∂η) - (∫ x, F x ∂η')| ≤
      ENNReal.ofReal (2 * C) *
        (∫⁻ q : Pos × Pos, ENNReal.ofReal (‖q.1 - q.2‖ ^ p) ∂π) ^ (1 / p) *
        ((∫⁻ x : Pos, G x ^ (p / (p - 1)) ∂η) +
          (∫⁻ x : Pos, G x ^ (p / (p - 1)) ∂η')) ^ (1 / (p / (p - 1))) := by
  have hppos : 0 < p / (p - 1) := by
    have hp1 : 0 < p - 1 := by linarith
    positivity
  have hp1p : 0 ≤ 1 / p := by positivity
  have hp'1p : 0 ≤ 1 / (p / (p - 1)) := by positivity
  -- integrability of F and compositions
  have hFη : Integrable F η := trkA3_integrable_of_bounded hFmeas hb hFb
  have hFη' : Integrable F η' := trkA3_integrable_of_bounded hFmeas hb hFb
  have hFfst_meas : Measurable (fun q : Pos × Pos => F q.1) :=
    hFmeas.comp measurable_fst
  have hFsnd_meas : Measurable (fun q : Pos × Pos => F q.2) :=
    hFmeas.comp measurable_snd
  have hFfst : Integrable (fun q : Pos × Pos => F q.1) π :=
    trkA3_integrable_of_bounded hFfst_meas hb (fun q => hFb q.1)
  have hFsnd : Integrable (fun q : Pos × Pos => F q.2) π :=
    trkA3_integrable_of_bounded hFsnd_meas hb (fun q => hFb q.2)
  -- identify the difference as an integral against π
  have hdiff : (∫ x, F x ∂η) - (∫ x, F x ∂η') =
      ∫ q : Pos × Pos, (F q.1 - F q.2) ∂π := by
    have h1 : (∫ x, F x ∂η) = ∫ q : Pos × Pos, F q.1 ∂π := by
      rw [← hπfst]
      exact integral_map measurable_fst.aemeasurable hFmeas.aestronglyMeasurable
    have h2 : (∫ x, F x ∂η') = ∫ q : Pos × Pos, F q.2 ∂π := by
      rw [← hπsnd]
      exact integral_map measurable_snd.aemeasurable hFmeas.aestronglyMeasurable
    rw [h1, h2, ← integral_sub hFfst hFsnd]
  have habs_int : Integrable (fun q : Pos × Pos => |F q.1 - F q.2|) π :=
    (hFfst.sub hFsnd).norm.congr (Filter.Eventually.of_forall fun q => by
      simp [Real.norm_eq_abs])
  have hstep1 : ENNReal.ofReal |(∫ x, F x ∂η) - (∫ x, F x ∂η')| ≤
      ∫⁻ q : Pos × Pos, ENNReal.ofReal |F q.1 - F q.2| ∂π := by
    rw [hdiff]
    calc ENNReal.ofReal |∫ q : Pos × Pos, (F q.1 - F q.2) ∂π|
        ≤ ENNReal.ofReal (∫ q : Pos × Pos, |F q.1 - F q.2| ∂π) :=
          ENNReal.ofReal_le_ofReal (abs_integral_le_integral_abs)
      _ = ∫⁻ q : Pos × Pos, ENNReal.ofReal |F q.1 - F q.2| ∂π :=
          ofReal_integral_eq_lintegral_ofReal habs_int
            (Filter.Eventually.of_forall fun q => abs_nonneg _)
  -- pointwise oscillation bound and comparison with a product of two functions
  let w : Pos × Pos → ℝ≥0∞ := fun q => ENNReal.ofReal ‖q.1 - q.2‖
  let H : Pos × Pos → ℝ≥0∞ := fun q => G q.1 + G q.2
  have hwmeas : Measurable w := by
    have hcont : Continuous (fun q : Pos × Pos => ‖q.1 - q.2‖) := by fun_prop
    exact ENNReal.measurable_ofReal.comp hcont.measurable
  have hHmeas : Measurable H := (hGmeas.comp measurable_fst).add (hGmeas.comp measurable_snd)
  have hstep2 : (∫⁻ q : Pos × Pos, ENNReal.ofReal |F q.1 - F q.2| ∂π) ≤
      ENNReal.ofReal C * ∫⁻ q : Pos × Pos, w q * H q ∂π := by
    calc (∫⁻ q : Pos × Pos, ENNReal.ofReal |F q.1 - F q.2| ∂π)
        ≤ ∫⁻ q : Pos × Pos,
            ENNReal.ofReal C * w q * H q ∂π := by
          refine lintegral_mono fun q => ?_
          exact hosc q.1 q.2
      _ = ENNReal.ofReal C * ∫⁻ q : Pos × Pos, w q * H q ∂π := by
          simp_rw [mul_assoc]
          exact lintegral_const_mul (μ := π) (ENNReal.ofReal C) (hwmeas.mul hHmeas)
  -- Hölder on the coupling
  let qconj : ℝ := p / (p - 1)
  have hpq : p.HolderConjugate qconj := by
    rw [Real.holderConjugate_iff]
    refine ⟨hp, ?_⟩
    have hp0 : p ≠ 0 := by linarith
    have hp1ne : p - 1 ≠ 0 := by linarith
    simp only [qconj]
    field_simp [hp0, hp1ne]
    ring
  have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq π hpq
    hwmeas.aemeasurable hHmeas.aemeasurable
  have hwpow : (∫⁻ q : Pos × Pos, w q ^ p ∂π) =
      ∫⁻ q : Pos × Pos, ENNReal.ofReal (‖q.1 - q.2‖ ^ p) ∂π := by
    refine lintegral_congr fun q => ?_
    simp only [w]
    exact ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by linarith : 0 ≤ p)
  -- bound the `H` norm using convexity and the marginals
  have hpowG_meas : Measurable (fun x : Pos => G x ^ qconj) :=
    trkA3_ennreal_pow_measurable hGmeas hppos
  have hHpow_le : (∫⁻ q : Pos × Pos, H q ^ qconj ∂π) ≤
      2 ^ qconj * ((∫⁻ x : Pos, G x ^ qconj ∂η) +
        (∫⁻ x : Pos, G x ^ qconj ∂η')) := by
    calc (∫⁻ q : Pos × Pos, H q ^ qconj ∂π)
        ≤ ∫⁻ q : Pos × Pos,
            2 ^ qconj * (G q.1 ^ qconj + G q.2 ^ qconj) ∂π := by
          refine lintegral_mono fun q => ?_
          simp only [H]
          exact ENNReal.add_rpow_le_two_rpow_mul_rpow_add_rpow
            (G q.1) (G q.2) hppos.le
      _ = 2 ^ qconj * ∫⁻ q : Pos × Pos,
            (G q.1 ^ qconj + G q.2 ^ qconj) ∂π := by
          rw [lintegral_const_mul _]
          exact (((hGmeas.comp measurable_fst).pow_const qconj).add
            ((hGmeas.comp measurable_snd).pow_const qconj))
      _ = 2 ^ qconj * ((∫⁻ q : Pos × Pos, G q.1 ^ qconj ∂π) +
            (∫⁻ q : Pos × Pos, G q.2 ^ qconj ∂π)) := by
          congr 1
          rw [lintegral_add_left]
          exact (hGmeas.comp measurable_fst).pow_const qconj
      _ = 2 ^ qconj * ((∫⁻ x : Pos, G x ^ qconj ∂η) +
            (∫⁻ x : Pos, G x ^ qconj ∂η')) := by
          congr 2
          · rw [← hπfst, lintegral_map hpowG_meas measurable_fst]
          · rw [← hπsnd, lintegral_map hpowG_meas measurable_snd]
  have hHnorm_le : (∫⁻ q : Pos × Pos, H q ^ qconj ∂π) ^ (1 / qconj) ≤
      2 * ((∫⁻ x : Pos, G x ^ qconj ∂η) +
        (∫⁻ x : Pos, G x ^ qconj ∂η')) ^ (1 / qconj) := by
    have h1 := ENNReal.rpow_le_rpow hHpow_le hp'1p
    refine h1.trans ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp'1p]
    have h2pow : (2 : ℝ≥0∞) ^ qconj = ENNReal.ofReal ((2 : ℝ) ^ qconj) := by
      rw [← ENNReal.ofReal_ofNat 2, ENNReal.ofReal_rpow_of_nonneg (by norm_num) hppos.le]
    rw [h2pow, ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (by norm_num) _) hp'1p]
    have hreal : ((2 : ℝ) ^ qconj) ^ (1 / qconj) = 2 := by
      rw [← Real.rpow_mul (by norm_num)]
      have hqne : qconj ≠ 0 := ne_of_gt hppos
      rw [mul_one_div, div_self hqne, Real.rpow_one]
    rw [hreal]
    simp only [one_div]
    have hexp : qconj⁻¹ = (p - 1) / p := by
      simp only [qconj]
      have hp0 : p ≠ 0 := by linarith
      have hp1 : p - 1 ≠ 0 := by linarith
      field_simp [hp0]
    rw [hexp]
    norm_num
  -- combine
  have hstep3 : ENNReal.ofReal C * ∫⁻ q : Pos × Pos, w q * H q ∂π ≤
      ENNReal.ofReal C *
        ((∫⁻ q : Pos × Pos, ENNReal.ofReal (‖q.1 - q.2‖ ^ p) ∂π) ^ (1 / p) *
          (∫⁻ q : Pos × Pos, H q ^ qconj ∂π) ^ (1 / qconj)) := by
    refine mul_le_mul_of_nonneg_left ?_ bot_le
    calc ∫⁻ q : Pos × Pos, w q * H q ∂π
        ≤ (∫⁻ q : Pos × Pos, w q ^ p ∂π) ^ (1 / p) *
            (∫⁻ q : Pos × Pos, H q ^ qconj ∂π) ^ (1 / qconj) := hholder
      _ = (∫⁻ q : Pos × Pos, ENNReal.ofReal (‖q.1 - q.2‖ ^ p) ∂π) ^ (1 / p) *
            (∫⁻ q : Pos × Pos, H q ^ qconj ∂π) ^ (1 / qconj) := by rw [hwpow]
  have hFinal : ENNReal.ofReal C *
        ((∫⁻ q : Pos × Pos, ENNReal.ofReal (‖q.1 - q.2‖ ^ p) ∂π) ^ (1 / p) *
          (∫⁻ q : Pos × Pos, H q ^ qconj ∂π) ^ (1 / qconj)) ≤
      ENNReal.ofReal (2 * C) *
        (∫⁻ q : Pos × Pos, ENNReal.ofReal (‖q.1 - q.2‖ ^ p) ∂π) ^ (1 / p) *
        ((∫⁻ x : Pos, G x ^ qconj ∂η) +
          (∫⁻ x : Pos, G x ^ qconj ∂η')) ^ (1 / qconj) := by
    calc ENNReal.ofReal C *
          ((∫⁻ q : Pos × Pos, ENNReal.ofReal (‖q.1 - q.2‖ ^ p) ∂π) ^ (1 / p) *
            (∫⁻ q : Pos × Pos, H q ^ qconj ∂π) ^ (1 / qconj))
        ≤ ENNReal.ofReal C *
            ((∫⁻ q : Pos × Pos, ENNReal.ofReal (‖q.1 - q.2‖ ^ p) ∂π) ^ (1 / p) *
              (2 * ((∫⁻ x : Pos, G x ^ qconj ∂η) +
                (∫⁻ x : Pos, G x ^ qconj ∂η')) ^ (1 / qconj))) := by
          refine mul_le_mul_of_nonneg_left ?_ bot_le
          exact mul_le_mul_of_nonneg_left hHnorm_le bot_le
      _ = ENNReal.ofReal (2 * C) *
            (∫⁻ q : Pos × Pos, ENNReal.ofReal (‖q.1 - q.2‖ ^ p) ∂π) ^ (1 / p) *
            ((∫⁻ x : Pos, G x ^ qconj ∂η) +
              (∫⁻ x : Pos, G x ^ qconj ∂η')) ^ (1 / qconj) := by
          have h2C : ENNReal.ofReal (2 * C) = ENNReal.ofReal C * 2 := by
            rw [show 2 * C = C * 2 by ring, ENNReal.ofReal_mul hC]
            norm_num
          rw [h2C]
          ring
  exact hstep1.trans (hstep2.trans (hstep3.trans hFinal))


/-- A measure with density bounded by `M` controls `lintegral`s by `M` times the Lebesgue
integral. -/
lemma trkA3_lintegral_le_smul_of_measure_le {μ : Measure Pos} {M : ℝ}
    (hμ : μ ≤ ENNReal.ofReal M • (volume : Measure Pos))
    {H : Pos → ℝ≥0∞} :
    (∫⁻ x : Pos, H x ∂μ) ≤ ENNReal.ofReal M * ∫⁻ x : Pos, H x ∂volume := by
  calc (∫⁻ x : Pos, H x ∂μ)
      ≤ ∫⁻ x : Pos, H x ∂(ENNReal.ofReal M • (volume : Measure Pos)) :=
        lintegral_mono' hμ le_rfl
    _ = ENNReal.ofReal M * ∫⁻ x : Pos, H x ∂(volume : Measure Pos) :=
        lintegral_smul_measure _ _

/-- Coupling/Hölder estimate with density bounds `η, η' ≤ M • volume`: the `η`/`η'` norms of
`G` are replaced by the Lebesgue `L^{p'}` norm, giving the explicit constants of block A3. -/
theorem trkA3_coupling_bound
    {π : Measure (Pos × Pos)} {η η' : Measure Pos}
    [IsProbabilityMeasure π] [IsProbabilityMeasure η] [IsProbabilityMeasure η']
    (hπfst : π.map Prod.fst = η) (hπsnd : π.map Prod.snd = η')
    {F : Pos → ℝ} (hFmeas : Measurable F) {b : ℝ} (hb : 0 ≤ b) (hFb : ∀ x, |F x| ≤ b)
    {G : Pos → ℝ≥0∞} (hGmeas : Measurable G)
    {p C M : ℝ} (hp : 1 < p) (hC : 0 ≤ C) (hM : 0 < M)
    (hη : η ≤ ENNReal.ofReal M • (volume : Measure Pos))
    (hη' : η' ≤ ENNReal.ofReal M • (volume : Measure Pos))
    (hosc : ∀ x y, ENNReal.ofReal |F x - F y| ≤
      ENNReal.ofReal C * ENNReal.ofReal ‖x - y‖ * (G x + G y)) :
    ENNReal.ofReal |(∫ x, F x ∂η) - (∫ x, F x ∂η')| ≤
      ENNReal.ofReal (2 * C * (2 * M) ^ (1 / (p / (p - 1)))) *
        (∫⁻ q : Pos × Pos, ENNReal.ofReal (‖q.1 - q.2‖ ^ p) ∂π) ^ (1 / p) *
        (∫⁻ x : Pos, G x ^ (p / (p - 1)) ∂(volume : Measure Pos)) ^
          (1 / (p / (p - 1))) := by
  let qconj : ℝ := p / (p - 1)
  have hppos : 0 < qconj := by
    have hp1 : 0 < p - 1 := by linarith
    dsimp [qconj]
    positivity
  have hp'1p : 0 ≤ 1 / qconj := by positivity
  have hpow_meas : Measurable (fun x : Pos => G x ^ qconj) :=
    trkA3_ennreal_pow_measurable hGmeas hppos
  have hbase := trkA3_coupling_holder hπfst hπsnd hFmeas hb hFb hGmeas hp hC hosc
  let W : ℝ≥0∞ := (∫⁻ q : Pos × Pos, ENNReal.ofReal (‖q.1 - q.2‖ ^ p) ∂π) ^ (1 / p)
  let T : ℝ≥0∞ := ∫⁻ x : Pos, G x ^ qconj ∂(volume : Measure Pos)
  have hA : (∫⁻ x : Pos, G x ^ qconj ∂η) ≤ ENNReal.ofReal M * T :=
    trkA3_lintegral_le_smul_of_measure_le hη (H := fun x => G x ^ qconj)
  have hB : (∫⁻ x : Pos, G x ^ qconj ∂η') ≤ ENNReal.ofReal M * T :=
    trkA3_lintegral_le_smul_of_measure_le hη' (H := fun x => G x ^ qconj)
  have hsum_le : (∫⁻ x : Pos, G x ^ qconj ∂η) + (∫⁻ x : Pos, G x ^ qconj ∂η') ≤
      ENNReal.ofReal (2 * M) * T := by
    have hadd := add_le_add hA hB
    have h2M : ENNReal.ofReal (2 * M) = 2 * ENNReal.ofReal M := by
      rw [show 2 * M = (2 : ℝ) * M from rfl,
        ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    rw [h2M]
    calc (∫⁻ x : Pos, G x ^ qconj ∂η) + (∫⁻ x : Pos, G x ^ qconj ∂η')
        ≤ ENNReal.ofReal M * T + ENNReal.ofReal M * T := hadd
      _ = 2 * ENNReal.ofReal M * T := by ring
  have hnorm_le : ((∫⁻ x : Pos, G x ^ qconj ∂η) +
        (∫⁻ x : Pos, G x ^ qconj ∂η')) ^ (1 / qconj) ≤
      ENNReal.ofReal ((2 * M) ^ (1 / qconj)) * T ^ (1 / qconj) := by
    have h1 := ENNReal.rpow_le_rpow hsum_le hp'1p
    refine h1.trans ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp'1p,
      ENNReal.ofReal_rpow_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * M) hp'1p]
  calc ENNReal.ofReal |(∫ x, F x ∂η) - (∫ x, F x ∂η')|
      ≤ ENNReal.ofReal (2 * C) * W *
          ((∫⁻ x : Pos, G x ^ qconj ∂η) +
            (∫⁻ x : Pos, G x ^ qconj ∂η')) ^ (1 / qconj) := hbase
    _ ≤ ENNReal.ofReal (2 * C) * W *
          (ENNReal.ofReal ((2 * M) ^ (1 / qconj)) * T ^ (1 / qconj)) := by
        exact mul_le_mul_of_nonneg_left hnorm_le bot_le
    _ = ENNReal.ofReal (2 * C * (2 * M) ^ (1 / qconj)) * W * T ^ (1 / qconj) := by
        have hcoef : ENNReal.ofReal (2 * C) * ENNReal.ofReal ((2 * M) ^ (1 / qconj)) =
            ENNReal.ofReal (2 * C * (2 * M) ^ (1 / qconj)) := by
          rw [← ENNReal.ofReal_mul (by linarith : 0 ≤ 2 * C)]
        rw [← hcoef]
        ring

end VPFPChaos.Tracking.A3
