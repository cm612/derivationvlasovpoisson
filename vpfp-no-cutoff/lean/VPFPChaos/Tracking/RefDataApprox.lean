module

public import VPFPChaos.Tracking.RefDataDefect
public import VPFPChaos.Tracking.MollifyTimeHolder
public import VPFPChaos.Tracking.MollifyDerivatives

/-!
# P3 support: every `IsData` datum is approximated by `RefData`

This file proves P3 obligation (i), `trkP3_IsDataApprox`: for every `IsData` datum,
every `N ≥ 2`, every `C₀' > 0` and every tolerance `η > 0`, choosing the space and
time scales of the joint mollification small enough produces a `RefData` datum with
defect at most `C₀' N^{-1/3}`, field error at most `η`, and reference-position `L¹`
error at most `C η`.

Main declarations: `trkP3_exists_inv_nat_le`, `trkP3_isData_approx`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.P3

open CoulombCutoff MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Convolution
open VPFPChaos.Tracking.Interface
open VPFPChaos.Tracking.S3
open VPFPChaos.Tracking.S2
open VPFPChaos.Tracking.S1

/-- For every `ε > 0` there is a natural `n` with `1/(n+1) ≤ ε`. -/
lemma trkP3_exists_inv_nat_le {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, 1 / ((n : ℝ) + 1) ≤ ε := by
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / ε)
  refine ⟨n, ?_⟩
  have hn1 : 0 < (n : ℝ) + 1 := by positivity
  rw [div_le_iff₀ hn1]
  have hlt : 1 / ε < (n : ℝ) := hn
  have hmul : 1 < (n : ℝ) * ε := (div_lt_iff₀ hε).mp hlt
  nlinarith

set_option maxHeartbeats 800000 in
/-- **P3 obligation (i)**: every `IsData` datum is approximated by `RefData`. -/
theorem trkP3_isData_approx : trkP3_IsDataApprox := by
  intro T C₀ m κ hT hm hκ
  obtain ⟨Cfin, hCfinpos, hHolderAll⟩ := trkP3_holder_bound hT hm hκ
  have hCfin_nn : 0 ≤ Cfin := hCfinpos.le
  refine ⟨T * Real.exp ((max 1 C₀) * T), mul_pos hT (Real.exp_pos _), ?_⟩
  intro N hN C₀' η hC₀' hη ν hν0 hν1 fIn W E γ hD
  have hC₀nn : 0 ≤ C₀ := by
    have hb := hD.field_le 0 ⟨le_refl 0, hT.le⟩ 0
    exact (norm_nonneg _).trans hb
  have hkC : 0 ≤ trkS3_kCUnitInt := trkS3_kCUnitInt_nonneg
  obtain ⟨M, Ccut, hMpos, hCcutpos, hDefect⟩ :=
    trkP3_defect_estimate hT hm hκ hD hν0 hν1
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 2) hN)
  let tgt : ℝ := C₀' * (N : ℝ) ^ (-(1 / 3 : ℝ))
  have htgt : 0 < tgt := mul_pos hC₀' (Real.rpow_pos_of_pos hNpos _)
  let Ktr : ℝ := T * Real.exp ((max 1 C₀) * T)
  have hKtrpos : 0 < Ktr := mul_pos hT (Real.exp_pos _)
  have hKtrnn : 0 ≤ Ktr := hKtrpos.le
  -- the truncation scale
  let h : ℝ := tgt / (16 * (M * trkS3_kCUnitInt + 1))
  have hden : 0 < 16 * (M * trkS3_kCUnitInt + 1) := by
    have : 0 < M * trkS3_kCUnitInt + 1 := by nlinarith
    positivity
  have hh : 0 < h := div_pos htgt hden
  let Bcoef : ℝ := Ccut * h ^ (-(3 : ℝ)) * Ktr
  have hBcoef_nn : 0 ≤ Bcoef := by
    dsimp [Bcoef]
    exact mul_nonneg (mul_nonneg hCcutpos.le (Real.rpow_nonneg hh.le _)) hKtrnn
  let tol : ℝ := min η (tgt / (4 * (Bcoef + 1)))
  have htol_pos : 0 < tol := by
    dsimp [tol]
    refine lt_min hη (div_pos htgt ?_)
    have : 0 < Bcoef + 1 := by linarith
    positivity
  -- choosing the space and time scales
  have harg1 : 0 < tol / (2 * (C₀ + 1)) := by positivity
  obtain ⟨n, hn⟩ := trkP3_exists_inv_nat_le harg1
  have hbase_pos : 0 < tol / (2 * (Cfin + 1)) := by positivity
  have harg2 : 0 < (tol / (2 * (Cfin + 1))) ^ (4 : ℝ) :=
    Real.rpow_pos_of_pos hbase_pos _
  obtain ⟨mm, hmm⟩ := trkP3_exists_inv_nat_le harg2
  let err : ℝ := C₀ * (1 / ((n : ℝ) + 1)) + Cfin * (1 / ((mm : ℝ) + 1)) ^ (1 / 4 : ℝ)
  have hterm1 : C₀ * (1 / ((n : ℝ) + 1)) ≤ tol / 2 := by
    have h1 : C₀ * (1 / ((n : ℝ) + 1)) ≤ C₀ * (tol / (2 * (C₀ + 1))) :=
      mul_le_mul_of_nonneg_left hn hC₀nn
    have hC₀1 : (0 : ℝ) < C₀ + 1 := by linarith
    have hratio : C₀ / (C₀ + 1) ≤ 1 := by
      rw [div_le_one hC₀1]; linarith
    have hEq : C₀ * (tol / (2 * (C₀ + 1))) = (C₀ / (C₀ + 1)) * (tol / 2) := by
      field_simp [hC₀1.ne', (by norm_num : (2 : ℝ) ≠ 0)]
    have h2 : C₀ * (tol / (2 * (C₀ + 1))) ≤ tol / 2 := by
      rw [hEq]
      calc (C₀ / (C₀ + 1)) * (tol / 2) ≤ 1 * (tol / 2) :=
            mul_le_mul_of_nonneg_right hratio (by positivity)
        _ = tol / 2 := one_mul _
    exact h1.trans h2
  have hterm2 : Cfin * (1 / ((mm : ℝ) + 1)) ^ (1 / 4 : ℝ) ≤ tol / 2 := by
    have hbase_nn : 0 ≤ 1 / ((mm : ℝ) + 1) := by positivity
    have hpowmono : (1 / ((mm : ℝ) + 1)) ^ (1 / 4 : ℝ) ≤
        ((tol / (2 * (Cfin + 1))) ^ (4 : ℝ)) ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow hbase_nn hmm (by norm_num)
    have hsimp : ((tol / (2 * (Cfin + 1))) ^ (4 : ℝ)) ^ (1 / 4 : ℝ) =
        tol / (2 * (Cfin + 1)) := by
      rw [← Real.rpow_mul hbase_pos.le]
      norm_num
    have h1 : Cfin * (1 / ((mm : ℝ) + 1)) ^ (1 / 4 : ℝ) ≤
        Cfin * (tol / (2 * (Cfin + 1))) := by
      refine mul_le_mul_of_nonneg_left ?_ hCfin_nn
      rw [← hsimp]
      exact hpowmono
    have hCfin1 : (0 : ℝ) < Cfin + 1 := by linarith
    have hratio : Cfin / (Cfin + 1) ≤ 1 := by
      rw [div_le_one hCfin1]; linarith
    have hEq : Cfin * (tol / (2 * (Cfin + 1))) = (Cfin / (Cfin + 1)) * (tol / 2) := by
      field_simp [hCfin1.ne', (by norm_num : (2 : ℝ) ≠ 0)]
    have h2 : Cfin * (tol / (2 * (Cfin + 1))) ≤ tol / 2 := by
      rw [hEq]
      calc (Cfin / (Cfin + 1)) * (tol / 2) ≤ 1 * (tol / 2) :=
            mul_le_mul_of_nonneg_right hratio (by positivity)
        _ = tol / 2 := one_mul _
    exact h1.trans h2
  have herr0 : 0 ≤ err := by
    dsimp only [err]
    positivity
  have herr_tol : err ≤ tol := by
    dsimp only [err]
    linarith [hterm1, hterm2]
  have herr_eta : err ≤ η := herr_tol.trans (min_le_left _ _)
  have herr_tgt4 : err ≤ tgt / 4 := by
    have hle2 : err ≤ tgt / (4 * (Bcoef + 1)) := herr_tol.trans (min_le_right _ _)
    have hdenB : 0 < 4 * (Bcoef + 1) := by
      have : 0 < Bcoef + 1 := by linarith
      positivity
    have hle : tgt / (4 * (Bcoef + 1)) ≤ tgt / 4 := by
      apply div_le_div_of_nonneg_left htgt.le (by norm_num)
      nlinarith [hBcoef_nn]
    exact hle2.trans hle
  -- field error estimate
  have hHolder := hHolderAll ν hν0 hν1 fIn W E γ hD
  have hErrEst : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : Pos,
      ‖E t x - trkP3_mollField T n mm E t x‖ ≤ err := by
    intro t ht x
    have h := trkP3_mollField_sub_le hT hD hCfin_nn hHolder n mm ht x
    rw [norm_sub_rev]
    exact h
  -- the defect bound
  have hDefectBound : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : Pos,
      ‖trkP3_conv (trkP3_rho fIn W (trkP3_sharpPath hT hD hν0 n mm) t) x
          - trkP3_mollField T n mm E t x‖ ≤ tgt := by
    intro t ht x
    have hb := hDefect n mm hh herr0 hErrEst t ht x
    refine hb.trans ?_
    have htail : 4 * M * trkS3_kCUnitInt * h ≤ tgt / 4 := by
      have hX1 : 0 < M * trkS3_kCUnitInt + 1 := by nlinarith
      have hratio : M * trkS3_kCUnitInt / (M * trkS3_kCUnitInt + 1) ≤ 1 := by
        rw [div_le_one hX1]; linarith
      have hEq : 4 * M * trkS3_kCUnitInt * h =
          (M * trkS3_kCUnitInt / (M * trkS3_kCUnitInt + 1)) * (tgt / 4) := by
        dsimp only [h]
        field_simp [hX1.ne', (by norm_num : (16 : ℝ) ≠ 0), (by norm_num : (4 : ℝ) ≠ 0)]
        ring
      rw [hEq]
      calc (M * trkS3_kCUnitInt / (M * trkS3_kCUnitInt + 1)) * (tgt / 4)
          ≤ 1 * (tgt / 4) := mul_le_mul_of_nonneg_right hratio (by positivity)
        _ = tgt / 4 := one_mul _
    have hBerr : Bcoef * err ≤ tgt / 4 := by
      have hle2 : err ≤ tgt / (4 * (Bcoef + 1)) := herr_tol.trans (min_le_right _ _)
      have h1 : Bcoef * err ≤ Bcoef * (tgt / (4 * (Bcoef + 1))) :=
        mul_le_mul_of_nonneg_left hle2 hBcoef_nn
      have hB1 : 0 < Bcoef + 1 := by linarith
      have hratio : Bcoef / (Bcoef + 1) ≤ 1 := by
        rw [div_le_one hB1]; linarith
      have hEq : Bcoef * (tgt / (4 * (Bcoef + 1))) =
          (Bcoef / (Bcoef + 1)) * (tgt / 4) := by
        field_simp [hB1.ne', (by norm_num : (4 : ℝ) ≠ 0)]
      have h2 : Bcoef * (tgt / (4 * (Bcoef + 1))) ≤ tgt / 4 := by
        rw [hEq]
        calc (Bcoef / (Bcoef + 1)) * (tgt / 4) ≤ 1 * (tgt / 4) :=
              mul_le_mul_of_nonneg_right hratio (by positivity)
          _ = tgt / 4 := one_mul _
      exact h1.trans h2
    have hEqB : Ccut * h ^ (-(3 : ℝ)) * (err * T * Real.exp ((max 1 C₀) * T))
        = Bcoef * err := by
      dsimp only [Bcoef, Ktr]
      ring
    rw [hEqB]
    nlinarith [htail, hBerr, herr_tgt4, htgt]
  -- assemble the RefData structure
  let E' : ℝ → Pos → Pos := trkP3_mollField T n mm E
  let γ' : Phase × C(ℝ≥0, Pos) → ℝ → Phase := trkP3_sharpPath hT hD hν0 n mm
  have hRefData : trkP3_RefData T C₀ m κ ν C₀' N fIn W E' γ' := by
    have hInitProb : IsProbabilityMeasure (initialMeasure fIn) :=
      trkS1_isProbabilityMeasure_initialMeasure fIn hD.mass
    have hWProb : IsProbabilityMeasure W := hD.wiener.isProbabilityMeasure
    have hOneProb : IsProbabilityMeasure (oneLaw fIn W) := by
      unfold oneLaw
      infer_instance
    refine
      { wiener := hD.wiener
        measurable := hD.measurable
        nonneg := hD.nonneg
        mass := hD.mass
        bound := hD.bound
        solves := ?_
        aemeasurable := ?_
        E_smooth := ?_
        E_deriv_bounded := ?_
        field_le := ?_
        field_lip := ?_
        defect := ?_
        time_holder := ?_ }
    · have hzeroW : ∀ᵐ w ∂W, noiseAt w 0 = 0 := by
        filter_upwards [wiener_ae_zero hD.wiener] with w hw
        simpa [noiseAt] using hw
      have hzero : ∀ᵐ p ∂(oneLaw fIn W), noiseAt p.2 0 = 0 :=
        (Measure.quasiMeasurePreserving_snd (μ := initialMeasure fIn) (ν := W)).ae hzeroW
      filter_upwards [hzero] with p hp
      exact trkP3_sharpPath_isRef hT hD hν0 n mm p hp
    · intro t ht
      have hcont := trkP3_sharpPath_continuous_eval hT hD hν0 hν1 n mm ht
      have hswap : Measurable (fun p : Phase × C(ℝ≥0, Pos) => (p.2, p.1)) :=
        measurable_snd.prodMk measurable_fst
      have hmeas : Measurable (fun p : Phase × C(ℝ≥0, Pos) => γ' p t) := by
        have h1 : Measurable (fun q : C(ℝ≥0, Pos) × Phase =>
            γ' (q.2, q.1) t) := hcont.measurable
        exact h1.comp hswap
      exact hmeas.aemeasurable
    · exact trkP3_mollField_contDiff hT hD n mm
    · intro j
      obtain ⟨M, _hM0, hM⟩ := trkP3_mollField_iteratedFDeriv_bound hT hD n mm j
      refine ⟨M, fun q hq => ?_⟩
      rcases q with ⟨t, x⟩
      exact hM t hq.1 x
    · intro t ht x
      exact trkP3_mollField_bounded hT hD n mm t x
    · intro t ht x y
      exact trkP3_mollField_lip hT hD n mm t x y
    · intro t ht x
      exact hDefectBound t ht x
    · refine ⟨Cfin, hCfinpos.le, ?_⟩
      exact trkP3_mollField_time_holder hT hD hCfin_nn hHolder n mm
  refine ⟨E', γ', hRefData, ?_, ?_⟩
  · intro t ht x
    have h := (hErrEst t ht x).trans herr_eta
    rw [norm_sub_rev]
    exact h
  · -- `L¹` coupling of the reference positions
    intro t ht
    have hInitProb : IsProbabilityMeasure (initialMeasure fIn) :=
      trkS1_isProbabilityMeasure_initialMeasure fIn hD.mass
    have hWProb : IsProbabilityMeasure W := hD.wiener.isProbabilityMeasure
    have hOneProb : IsProbabilityMeasure (oneLaw fIn W) := by
      unfold oneLaw
      infer_instance
    have htraj : ∀ᵐ p ∂(oneLaw fIn W), ∀ u ∈ Icc (0 : ℝ) T,
        ‖(γ p u).1 - (γ' p u).1‖ ≤ err * T * Real.exp ((max 1 C₀) * T) := by
      have hzeroW : ∀ᵐ w ∂W, noiseAt w 0 = 0 := by
        filter_upwards [wiener_ae_zero hD.wiener] with w hw
        simpa [noiseAt] using hw
      have hzero : ∀ᵐ p ∂(oneLaw fIn W), noiseAt p.2 0 = 0 :=
        (Measure.quasiMeasurePreserving_snd (μ := initialMeasure fIn) (ν := W)).ae hzeroW
      filter_upwards [hzero, hD.solves] with p hpzero hpRef u hu
      have hRefSharp : IsRef ν (trkP3_mollField T n mm E) T p.1 p.2 (γ' p) :=
        trkP3_sharpPath_isRef hT hD hν0 n mm p hpzero
      have hlipSharp : ∀ r ∈ Icc (0 : ℝ) T, ∀ x y : Pos,
          ‖trkP3_mollField T n mm E r x - trkP3_mollField T n mm E r y‖ ≤ C₀ * ‖x - y‖ :=
        fun r _ x y => trkP3_mollField_lip hT hD n mm r x y
      have hdist := trkS3_isRef_dist_le hT.le hν0 hD.field_lip hlipSharp hErrEst herr0
        hpzero hpRef hRefSharp u hu
      have hpos'' : ‖(γ p u).1 - (γ' p u).1‖ ≤ ‖γ p u - γ' p u‖ :=
        norm_fst_le (γ p u - γ' p u)
      exact hpos''.trans hdist
    have hmono : ∫⁻ p : Phase × C(ℝ≥0, Pos),
        ENNReal.ofReal ‖(γ' p t).1 - (γ p t).1‖ ∂(oneLaw fIn W) ≤
        ENNReal.ofReal (err * T * Real.exp ((max 1 C₀) * T)) := by
      have := lintegral_mono_ae (μ := oneLaw fIn W)
        (f := fun p => ENNReal.ofReal ‖(γ' p t).1 - (γ p t).1‖)
        (g := fun _ => ENNReal.ofReal (err * T * Real.exp ((max 1 C₀) * T))) ?_
      · simpa [lintegral_const, measure_univ, mul_one] using this
      filter_upwards [htraj] with p hp
      have h := hp t ht
      have hsym : ‖(γ' p t).1 - (γ p t).1‖ ≤ err * T * Real.exp ((max 1 C₀) * T) := by
        rw [norm_sub_rev]; exact h
      exact ENNReal.ofReal_le_ofReal hsym
    refine hmono.trans ?_
    have hle : err * T * Real.exp ((max 1 C₀) * T) ≤
        (T * Real.exp ((max 1 C₀) * T)) * η := by
      have h1 : err * T * Real.exp ((max 1 C₀) * T) ≤
          η * T * Real.exp ((max 1 C₀) * T) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right herr_eta hT.le)
          (Real.exp_pos _).le
      have h2 : η * T * Real.exp ((max 1 C₀) * T) =
          (T * Real.exp ((max 1 C₀) * T)) * η := by ring
      exact h1.trans (le_of_eq h2)
    exact ENNReal.ofReal_le_ofReal hle

end VPFPChaos.Tracking.P3
