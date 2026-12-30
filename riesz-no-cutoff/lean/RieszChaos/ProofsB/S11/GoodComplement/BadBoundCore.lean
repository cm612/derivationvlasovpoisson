module

public import RieszChaos.ProofsB.S11.GoodComplement.Moments
public import RieszChaos.ProofsB.S11.GoodComplement.CrudeMain
public import RieszChaos.ProofsB.S11Aux
public import RieszChaos.ProofsB.S11TermsBase
public import RieszChaos.ProofsB.S4.S4GoodMeas
public import RieszChaos.ProofsB.S10.R1.R1Bad

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped BigOperators Topology ENNReal InnerProductSpace

namespace RieszChaos.ProofsB.S11

open RieszChaos
open RieszChaos.ProofsB.S10
open RieszChaos.ProofsB.S5Additive

/-! ## Elementary arithmetic helpers -/

lemma holder_pow_eq {M N P D : ℝ} (hM : 0 ≤ M) (hN : 0 < N) :
    (M * N ^ P) ^ (3 / 4 : ℝ) * (N ^ (-D)) ^ (1 / 4 : ℝ) =
      M ^ (3 / 4 : ℝ) * N ^ ((3 * P - D) / 4) := by
  have hNP : 0 ≤ N ^ P := Real.rpow_nonneg hN.le _
  calc (M * N ^ P) ^ (3 / 4 : ℝ) * (N ^ (-D)) ^ (1 / 4 : ℝ)
      = (M ^ (3 / 4 : ℝ) * (N ^ P) ^ (3 / 4 : ℝ)) *
          (N ^ (-D)) ^ (1 / 4 : ℝ) := by
        rw [Real.mul_rpow hM hNP]
    _ = (M ^ (3 / 4 : ℝ) * N ^ (P * (3 / 4))) *
          N ^ ((-D) * (1 / 4)) := by
        rw [Real.rpow_mul hN.le P (3 / 4 : ℝ),
          Real.rpow_mul hN.le (-D) (1 / 4 : ℝ)]
    _ = M ^ (3 / 4 : ℝ) *
          (N ^ (P * (3 / 4)) * N ^ ((-D) * (1 / 4))) := by ring
    _ = M ^ (3 / 4 : ℝ) * N ^ (P * (3 / 4) + (-D) * (1 / 4)) := by
        rw [Real.rpow_add hN]
    _ = M ^ (3 / 4 : ℝ) * N ^ ((3 * P - D) / 4) := by
        congr 3
        ring

lemma row_d_nonneg {row : ScalesRow} (hrow : IsSignScaleRow row) :
    0 ≤ (row.d : ℝ) := by
  rcases hrow with rfl | rfl <;> norm_num [scalesRowSubcritical, scalesRowCoulomb]

lemma alpha_le_two_of_row_d_le {α : ℝ} {row : ScalesRow}
    (hrow : IsSignScaleRow row) (hd : (row.d : ℝ) ≤ 2 - α) : α ≤ 2 := by
  have h0 := row_d_nonneg hrow
  linarith

lemma transcostBound_ge_pow_neg (row : ScalesRow) (hrow : IsSignScaleRow row)
    {N : ℕ} (hN : 1 ≤ N) :
    (N : ℝ) ^ (-2 : ℝ) ≤ transcostBound row N := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hN)
  have hrowvals : (0 : ℝ) ≤ (row.d : ℝ) ∧ (row.d : ℝ) ≤ 1 ∧
      (0 : ℝ) ≤ (row.Rstar : ℝ) ∧ (row.Rstar : ℝ) ≤ 1 ∧
      (0 : ℝ) ≤ (row.h : ℝ) ∧ (row.h : ℝ) ≤ 1 := by
    rcases hrow with rfl | rfl <;>
      norm_num [scalesRowSubcritical, scalesRowCoulomb]
  rcases hrowvals with ⟨hd0, hd1, hR0, hR1, hh0, hh1⟩
  have hRpos : 0 < signRstar row N := lengthScale_pos (row.Rstar : ℝ) hN
  have hRle : signRstar row N ≤ 1 := by
    unfold signRstar lengthScale
    exact Real.rpow_le_one_of_one_le_of_nonpos hN1 (by linarith)
  have hRge : (N : ℝ) ^ (-1 : ℝ) ≤ signRstar row N := by
    unfold signRstar lengthScale
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have hHle : signH row N ≤ 1 := signH_le_one'' row hrow hN
  have hHge : (N : ℝ) ^ (-1 : ℝ) ≤ signH row N := by
    unfold signH lengthScale
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have hRd_ge : (N : ℝ) ^ (-1 : ℝ) ≤ signRstar row N ^ (row.d : ℝ) := by
    have hself : signRstar row N ≤ signRstar row N ^ (row.d : ℝ) :=
      Real.self_le_rpow_of_le_one hRpos.le hRle hd1
    exact le_trans hRge hself
  have hHd_ge : (N : ℝ) ^ (-1 : ℝ) ≤ signH row N ^ (row.d : ℝ) := by
    have hself : signH row N ≤ signH row N ^ (row.d : ℝ) :=
      Real.self_le_rpow_of_le_one (signH_pos'' row hN).le hHle hd1
    exact le_trans hHge hself
  have hNinv0 : 0 ≤ (N : ℝ) ^ (-1 : ℝ) := Real.rpow_nonneg hN0.le _
  have hprod_ge : (N : ℝ) ^ (-2 : ℝ) ≤
      signRstar row N ^ (row.d : ℝ) * signH row N ^ (row.d : ℝ) := by
    have hmul := mul_le_mul hRd_ge hHd_ge hNinv0
      (Real.rpow_nonneg hRpos.le _)
    have hpow : (N : ℝ) ^ (-1 : ℝ) * (N : ℝ) ^ (-1 : ℝ) =
        (N : ℝ) ^ (-2 : ℝ) := by
      rw [← Real.rpow_add hN0]
      norm_num
    rw [hpow] at hmul
    exact hmul
  have hHd0 : 0 ≤ signH row N ^ (row.d : ℝ) :=
    Real.rpow_nonneg (signH_pos'' row hN).le _
  have hBd0 : 0 ≤ signB row N ^ (1 + (row.d : ℝ)) :=
    Real.rpow_nonneg (signB_pos' row hN).le _
  have hBpd0 : 0 ≤ signBPrime row N ^ (1 + (row.d : ℝ)) :=
    Real.rpow_nonneg (signBPrime_pos' row hN).le _
  have hmpos : 0 < signm row N := signm_pos row hN
  have hbr0 : 0 ≤ (signH row N) ^ 2 * signBPrime row N ^ (1 + (row.d : ℝ)) +
      (signH row N) ^ 4 * signB row N ^ (1 + (row.d : ℝ)) + (N : ℝ)⁻¹ := by
    have h1 : 0 ≤ (signH row N) ^ 2 * signBPrime row N ^ (1 + (row.d : ℝ)) :=
      mul_nonneg (sq_nonneg _) hBpd0
    have h2 : 0 ≤ (signH row N) ^ 4 * signB row N ^ (1 + (row.d : ℝ)) :=
      mul_nonneg (by positivity) hBd0
    have h3 : 0 ≤ (N : ℝ)⁻¹ := by positivity
    linarith
  have hX0 : 0 ≤
      (N : ℝ) * signm row N ^ 2 * signB row N ^ (1 + (row.d : ℝ)) +
        (N : ℝ) * (signH row N) ^ 2 *
          ((signH row N) ^ 2 * signBPrime row N ^ (1 + (row.d : ℝ)) +
            (signH row N) ^ 4 * signB row N ^ (1 + (row.d : ℝ)) +
            (N : ℝ)⁻¹) := by
    have h1 : 0 ≤ (N : ℝ) * signm row N ^ 2 *
        signB row N ^ (1 + (row.d : ℝ)) :=
      mul_nonneg (mul_nonneg (by positivity) (sq_nonneg _)) hBd0
    have h2 : 0 ≤ (N : ℝ) * (signH row N) ^ 2 * ((signH row N) ^ 2 *
          signBPrime row N ^ (1 + (row.d : ℝ)) +
          (signH row N) ^ 4 * signB row N ^ (1 + (row.d : ℝ)) +
          (N : ℝ)⁻¹) :=
      mul_nonneg (mul_nonneg (by positivity) (sq_nonneg _)) hbr0
    linarith
  have hRd0 : 0 ≤ signRstar row N ^ (row.d : ℝ) :=
    Real.rpow_nonneg hRpos.le _
  have hTB_ge_first : signRstar row N ^ (row.d : ℝ) * signH row N ^ (row.d : ℝ) ≤
      transcostBound row N := by
    unfold transcostBound
    have hHle : signH row N ^ (row.d : ℝ) ≤
        signH row N ^ (row.d : ℝ) +
          (N : ℝ) * signm row N ^ 2 * signB row N ^ (1 + (row.d : ℝ)) +
          (N : ℝ) * (signH row N) ^ 2 *
            ((signH row N) ^ 2 * signBPrime row N ^ (1 + (row.d : ℝ)) +
              (signH row N) ^ 4 * signB row N ^ (1 + (row.d : ℝ)) +
              (N : ℝ)⁻¹) := by
      linarith [hX0]
    exact mul_le_mul_of_nonneg_left hHle hRd0
  exact le_trans hprod_ge hTB_ge_first

/-! ## Interval integration on the open interval `(a,b)` -/

lemma intervalIntegral_le_of_pointwise_le_Ioo {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hfg : ∀ u ∈ Set.Ioo a b, f u ≤ g u)
    (hg0 : ∀ u ∈ Set.Icc a b, 0 ≤ g u)
    (hg : IntervalIntegrable g volume a b) :
    ∫ u in a..b, f u ≤ ∫ u in a..b, g u := by
  by_cases hf : IntervalIntegrable f volume a b
  · exact intervalIntegral.integral_mono_on_of_le_Ioo hab hf hg hfg
  · rw [intervalIntegral.integral_undef hf]
    exact intervalIntegral.integral_nonneg hab hg0

/-! ## Hölder bound on the bad-event set -/

lemma integral_bad_crudeH_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B : Set Ω} (hB : MeasurableSet B)
    {H : Ω → ℝ} (hHmeas : Measurable H) (hHnn : ∀ x, 0 ≤ H x)
    {C Mp : ℝ} (hC : 0 ≤ C) (hMp : 0 ≤ Mp)
    (hHL43 : ∫⁻ x, ENNReal.ofReal (H x ^ (4 / 3 : ℝ)) ∂μ ≤ ENNReal.ofReal C)
    (hprob : μ.real B ≤ Mp) :
    ∫ x in B, H x ∂μ ≤ C ^ (3 / 4 : ℝ) * Mp ^ (1 / 4 : ℝ) := by
  let f : Ω → ℝ := B.indicator H
  have hfnn : ∀ x, 0 ≤ f x := by
    intro x
    by_cases hx : x ∈ B
    · simp only [f, Set.indicator_of_mem hx]
      exact hHnn x
    · simp only [f, Set.indicator_of_notMem hx]
      exact le_rfl
  have hfmeas : AEStronglyMeasurable f μ :=
    (hHmeas.indicator hB).aestronglyMeasurable
  have hint_eq : ∫ x, f x ∂μ = ∫ x in B, H x ∂μ := by
    simpa [f] using (integral_indicator (μ := μ) (f := H) hB)
  have hEqL : (∫⁻ x, ENNReal.ofReal (f x) ∂μ) =
      ∫⁻ x in B, ENNReal.ofReal (H x) ∂μ := by
    have hfun : (fun x => ENNReal.ofReal (f x)) =
        B.indicator (fun x => ENNReal.ofReal (H x)) := by
      funext x
      by_cases hx : x ∈ B <;> simp [f, Set.indicator_of_mem, Set.indicator_of_notMem, hx]
    rw [hfun, lintegral_indicator hB]
  have hholder := RieszChaos.ProofsB.S10.R1.holder_bad_lintegral_le
    (μ := μ) (B := B) hB hHmeas hHnn hC hHL43 hprob hMp
  have hBpow0 : 0 ≤ C ^ (3 / 4 : ℝ) * Mp ^ (1 / 4 : ℝ) :=
    mul_nonneg (Real.rpow_nonneg hC _) (Real.rpow_nonneg hMp _)
  calc ∫ x in B, H x ∂μ
      = ∫ x, f x ∂μ := hint_eq.symm
    _ = ENNReal.toReal (∫⁻ x, ENNReal.ofReal (f x) ∂μ) :=
        integral_eq_lintegral_of_nonneg_ae
          (Eventually.of_forall hfnn) hfmeas
    _ = ENNReal.toReal (∫⁻ x in B, ENNReal.ofReal (H x) ∂μ) := by rw [hEqL]
    _ ≤ ENNReal.toReal (ENNReal.ofReal (C ^ (3 / 4 : ℝ) * Mp ^ (1 / 4 : ℝ))) :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hholder
    _ = C ^ (3 / 4 : ℝ) * Mp ^ (1 / 4 : ℝ) := ENNReal.toReal_ofReal hBpow0

/-! ## Inner integral bound for the bad part -/

lemma bad_inner_integral_le
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ}
    (hbase : BaseProfile α T f) (hα : IsRieszExponent α)
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    {hs : s ∈ Set.Icc (0 : ℝ) T} (hN : 1 ≤ N)
    (i j : Fin N) (hij : i ≠ j) {u : ℝ}
    (hu : u ∈ Set.Ioo (0 : ℝ) (signH row N))
    {C0 K : ℝ} (hC0 : 0 ≤ C0)
    (hCrude : ∀ Z : Config N,
      |predictionLT α T f χ row flow n s N i j u Z| ≤
        C0 * (N : ℝ) ^ K * crudeH α Z)
    (hCrudeInt : Integrable (fun Z : Config N => crudeH α Z) (productLaw f s N)) :
    (∫ Z : Config N,
        (1 - goodInd α T f χ flow s N Z) *
          ((1 - transEta χ row N u * switchCij χ row N i j Z) *
            |predictionLT α T f χ row flow n s N i j u Z|)
        ∂(productLaw f s N)) ≤
      C0 * (N : ℝ) ^ K *
        (∫ Z in {Z : Config N | ¬ PredictionGood 1 α T f χ flow s N Z},
          crudeH α Z ∂(productLaw f s N)) := by
  let μ := productLaw f s N
  let bad : Set (Config N) := {Z | ¬ PredictionGood 1 α T f χ flow s N Z}
  let cut : Config N → ℝ := fun Z =>
    1 - transEta χ row N u * switchCij χ row N i j Z
  let LT : Config N → ℝ := fun Z =>
    |predictionLT α T f χ row flow n s N i j u Z|
  let c : ℝ := C0 * (N : ℝ) ^ K
  have hc0 : 0 ≤ c := mul_nonneg hC0 (Real.rpow_nonneg (Nat.cast_nonneg N) _)
  have hgoodmeas : MeasurableSet {Z : Config N | PredictionGood 1 α T f χ flow s N Z} :=
    measurableSet_predictionGood 1 hα hbase.toC2 hχ flow hs N
  have hgoodmeas_bad : MeasurableSet bad := hgoodmeas.compl
  let fbad : Config N → ℝ := fun Z =>
    (1 - goodInd α T f χ flow s N Z) * (cut Z * LT Z)
  let g : Config N → ℝ := fun Z =>
    (1 - goodInd α T f χ flow s N Z) * (c * crudeH α Z)
  have hf_le_g : ∀ Z, fbad Z ≤ g Z := by
    intro Z
    have hgI := goodInd_mem_Icc (α := α) (T := T) (f := f) (χ := χ)
      (flow := flow) (s := s) (N := N) Z
    have hcut := oneMinus_mem_Icc (χ := χ) hχ row hN hu.1.le i j Z
    have hLTbound : LT Z ≤ c * crudeH α Z := by
      simpa [c, LT] using hCrude Z
    have hmidle : cut Z * LT Z ≤ c * crudeH α Z := by
      simpa using mul_le_mul hcut.2 hLTbound (abs_nonneg _) zero_le_one
    have hleft0 : 0 ≤ 1 - goodInd α T f χ flow s N Z := by linarith [hgI.1]
    have hprod := mul_le_mul_of_nonneg_left hmidle hleft0
    simpa [fbad, g] using hprod
  have hgnn : ∀ Z, 0 ≤ g Z := by
    intro Z
    have hgI := goodInd_mem_Icc (α := α) (T := T) (f := f) (χ := χ)
      (flow := flow) (s := s) (N := N) Z
    have hleft : 0 ≤ 1 - goodInd α T f χ flow s N Z := by linarith [hgI.1]
    exact mul_nonneg hleft (mul_nonneg hc0 (crudeH_nonneg α Z))
  have hgoodInt : Integrable (fun Z : Config N =>
      (1 - goodInd α T f χ flow s N Z) * crudeH α Z) μ :=
    one_sub_goodInd_mul_integrable hgoodmeas (by simpa [μ] using hCrudeInt)
  have hg_int : Integrable g μ := by
    have h1 := hgoodInt.const_mul c
    refine h1.congr ?_
    filter_upwards with Z
    simp only [g]
    ring
  have hle := integral_le_of_pointwise_le (μ := μ) hf_le_g hgnn hg_int
  have hEqBad : (fun Z : Config N =>
      (1 - goodInd α T f χ flow s N Z) * crudeH α Z) =
      bad.indicator (fun Z => crudeH α Z) := by
    funext Z
    by_cases h : PredictionGood 1 α T f χ flow s N Z
    · have hnot : Z ∉ bad := by simp [bad, h]
      have hgval : goodInd α T f χ flow s N Z = 1 := by
        unfold goodInd
        simp [h]
      rw [Set.indicator_of_notMem hnot]
      simp [hgval]
    · have hmem : Z ∈ bad := by simp [bad, h]
      have hgval : goodInd α T f χ flow s N Z = 0 := by
        unfold goodInd
        simp [h]
      rw [Set.indicator_of_mem hmem]
      simp [hgval]
  have hIntBadEq : (∫ Z : Config N,
      (1 - goodInd α T f χ flow s N Z) * crudeH α Z ∂μ) =
      ∫ Z in bad, crudeH α Z ∂μ := by
    rw [hEqBad]
    exact integral_indicator hgoodmeas_bad
  have hIntG : (∫ Z : Config N, g Z ∂μ) =
      c * (∫ Z in bad, crudeH α Z ∂μ) := by
    have hg_eq_mul : (fun Z : Config N => g Z) =
        fun Z => c * ((1 - goodInd α T f χ flow s N Z) * crudeH α Z) := by
      funext Z
      simp only [g]
      ring
    rw [hg_eq_mul, integral_const_mul]
    rw [hIntBadEq]
  have hfinal : ∫ Z : Config N, fbad Z ∂μ ≤
      c * (∫ Z in bad, crudeH α Z ∂μ) := by
    calc ∫ Z : Config N, fbad Z ∂μ ≤ ∫ Z : Config N, g Z ∂μ := hle
      _ = c * (∫ Z in bad, crudeH α Z ∂μ) := hIntG
  simpa [fbad, cut, LT, c, μ, bad] using hfinal

lemma transcostBadPart_nonneg
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ}
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row) (hN : 1 ≤ N) :
    0 ≤ transcostBadPart α T f χ row flow n s N := by
  unfold transcostBadPart
  refine mul_nonneg (by positivity) ?_
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
  refine intervalIntegral.integral_nonneg (signH_pos'' row hN).le fun u hu => ?_
  refine integral_nonneg fun Z => ?_
  have hgI := goodInd_mem_Icc (α := α) (T := T) (f := f) (χ := χ)
    (flow := flow) (s := s) (N := N) Z
  have hcut := oneMinus_mem_Icc (χ := χ) hχ row hN hu.1 i j Z
  have hleft : 0 ≤ 1 - goodInd α T f χ flow s N Z := by linarith [hgI.1]
  have hmid : 0 ≤ (1 - transEta χ row N u * switchCij χ row N i j Z) *
      |predictionLT α T f χ row flow n s N i j u Z| :=
    mul_nonneg hcut.1 (abs_nonneg _)
  exact mul_nonneg hleft hmid


end RieszChaos.ProofsB.S11
