module

public import VPFPChaos.Tracking.X2.DRowMoment

/-!
# X2: the maximal-row moment estimate

This file applies the exponential-tail moment bound to the maximal row of the initial
configuration and records the resulting `L^r` estimate in the form used by
`trkX2_lpNorm_D_le_of_components`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.X2

open CoulombCutoff MeasureTheory ProbabilityTheory Set Classical
open VPFPChaos.Tracking.Interface
open scoped NNReal ENNReal

/-- The initial position configuration is measurable. -/
lemma trkX2_measurable_initX {N : ℕ} :
    Measurable fun ω : Config N × Noise N => trkX2_initX ω := by
  unfold trkX2_initX
  refine measurable_pi_iff.2 fun i => ?_
  exact measurable_fst.comp ((measurable_pi_apply i).comp measurable_fst)

/-- The `ℝ≥0∞` maximal row equals the `ofReal` of the real maximal row. -/
lemma trkX2_maxRow_eq_ofReal {N : ℕ} (hN : 0 < N) (R : ℝ) (hR : 0 ≤ R)
    (X : Fin N → Pos) :
    trkX2_maxRow R N X = ENNReal.ofReal (trkX2_maxRowReal R N X) := by
  classical
  haveI : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  unfold trkX2_maxRow trkX2_maxRowReal
  simp_rw [trkX2_row_eq_ofReal hN R hR X]
  obtain ⟨i0, -, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin N))
    (fun i => trkX2_rowReal R N X i) Finset.univ_nonempty
  have hsup : (⨆ i : Fin N, trkX2_rowReal R N X i) = trkX2_rowReal R N X i0 := by
    refine le_antisymm ?_ ?_
    · exact ciSup_le (fun i => hmax i (Finset.mem_univ i))
    · exact le_ciSup (Set.finite_range _).bddAbove i0
  rw [hsup]
  have hsupE : (⨆ i : Fin N, ENNReal.ofReal (trkX2_rowReal R N X i))
      = ENNReal.ofReal (trkX2_rowReal R N X i0) := by
    refine le_antisymm ?_ ?_
    · exact ciSup_le (fun i =>
        ENNReal.ofReal_le_ofReal (hmax i (Finset.mem_univ i)))
    · exact le_ciSup (f := fun i : Fin N => ENNReal.ofReal (trkX2_rowReal R N X i))
        (Set.finite_range _).bddAbove i0
  exact hsupE

/-- **Moment bound for the maximal row** (explicit tail-integral form). -/
theorem trkX2_maxRowReal_moment_le {fIn : Phase → ℝ} {C0 m κ : ℝ}
    {W : Measure C(ℝ≥0, Pos)} (hW : IsWienerMeasure W)
    (hmass : ∫⁻ z : Phase, ENNReal.ofReal (fIn z) = 1)
    (hfm : Measurable fIn) (hnn : ∀ z : Phase, 0 ≤ fIn z)
    (hC0 : 0 < C0) (hm : 3 < m) (hκ : 0 < κ)
    (hbound : ∀ z : Phase,
      fIn z ≤ C0 * (1 + ‖z.1‖ ^ 2) ^ (-(m / 2)) * Real.exp (-(κ * ‖z.2‖ ^ 2)))
    {N : ℕ} (hN : 2 ≤ N) {R : ℝ} (hR : 0 < R) {r : ℝ} (hr : 1 ≤ r) :
    ∫⁻ ω : Config N × Noise N,
        ENNReal.ofReal ((trkX2_maxRowReal R N (trkX2_initX ω)) ^ r)
        ∂(sampleLaw N fIn W)
      ≤ ENNReal.ofReal
          ((((Real.exp 1 - 1) * trkX2_rowMeanConst C0 m κ)
              + Real.log (N : ℝ) / ((N : ℝ) * R ^ 2)) ^ r
            + (2 : ℝ) ^ (r - 1) *
                (r * ((1 / ((N : ℝ) * R ^ 2)) ^ r * Real.Gamma r)
                  + r * (((Real.exp 1 - 1) * trkX2_rowMeanConst C0 m κ)
                      + Real.log (N : ℝ) / ((N : ℝ) * R ^ 2)) ^ (r - 1) *
                    (1 / ((N : ℝ) * R ^ 2)))) := by
  classical
  haveI hWprob : IsProbabilityMeasure W := hW.isProbabilityMeasure
  haveI hμprob : IsProbabilityMeasure (initialMeasure fIn) :=
    trkX2_initialMeasure_isProb fIn hmass
  haveI hnoiseProb : IsProbabilityMeasure (Measure.pi fun _ : Fin N => W) := inferInstance
  haveI hsampleProb : IsProbabilityMeasure (sampleLaw N fIn W) := by
    unfold sampleLaw
    infer_instance
  have hNposNat : 0 < N := by omega
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hNposNat
  have hNge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hR2pos : 0 < R ^ 2 := pow_pos hR 2
  have hlam : 0 < (N : ℝ) * R ^ 2 := mul_pos hNpos hR2pos
  set K : ℝ := trkX2_rowMeanConst C0 m κ with hK
  have hK0 : 0 ≤ K := by
    rw [hK]
    exact trkX2_rowMeanConst_nonneg hC0.le
  have hexp1 : (0 : ℝ) ≤ Real.exp 1 - 1 := by
    have := Real.add_one_le_exp 1
    linarith
  set s0 : ℝ := (Real.exp 1 - 1) * K with hs0def
  have hs0 : 0 ≤ s0 := mul_nonneg hexp1 hK0
  have htail : ∀ u : ℝ, s0 ≤ u →
      (sampleLaw N fIn W)
          {ω : Config N × Noise N | u ≤ trkX2_maxRowReal R N (trkX2_initX ω)}
        ≤ ENNReal.ofReal ((N : ℝ) * Real.exp
            (-(((N : ℝ) * R ^ 2) * (u - s0)))) := by
    intro u hu
    have hu0 : 0 ≤ u := le_trans hs0 hu
    have h := trkX2_maxRow_tail_le (C0 := C0) (m := m) (κ := κ) (W := W)
      hW hmass hfm hnn hC0 hm hκ hbound hN hR hu0
    refine h.trans (le_of_eq ?_)
    congr 2
    rw [hs0def, hK]
    ring
  have hXmeas : AEMeasurable
      (fun ω : Config N × Noise N => trkX2_maxRowReal R N (trkX2_initX ω))
      (sampleLaw N fIn W) :=
    ((trkX2_measurable_maxRowReal R N).comp trkX2_measurable_initX).aemeasurable
  have hXnn : ∀ ω : Config N × Noise N,
      0 ≤ trkX2_maxRowReal R N (trkX2_initX ω) := fun ω =>
    trkX2_maxRowReal_nonneg (by omega) R _
  have hres := trkX2_exp_tail_moment_le (P := sampleLaw N fIn W)
    hXmeas hXnn hr hs0 hlam hNge1 htail
  simpa [hs0def, hK] using hres


/-- **`L^r` moment bound for the maximal row** under `1 ≤ N R²`. -/
theorem trkX2_maxRowReal_moment_le_L {fIn : Phase → ℝ} {C0 m κ : ℝ}
    {W : Measure C(ℝ≥0, Pos)} (hW : IsWienerMeasure W)
    (hmass : ∫⁻ z : Phase, ENNReal.ofReal (fIn z) = 1)
    (hfm : Measurable fIn) (hnn : ∀ z : Phase, 0 ≤ fIn z)
    (hC0 : 0 < C0) (hm : 3 < m) (hκ : 0 < κ)
    (hbound : ∀ z : Phase,
      fIn z ≤ C0 * (1 + ‖z.1‖ ^ 2) ^ (-(m / 2)) * Real.exp (-(κ * ‖z.2‖ ^ 2)))
    {N : ℕ} (hN : 2 ≤ N) {R : ℝ} (hR : 0 < R) {r : ℝ} (hr : 1 ≤ r)
    (hlam : 1 ≤ (N : ℝ) * R ^ 2) :
    ∃ C : ℝ, 0 < C ∧
      ∫⁻ ω : Config N × Noise N,
          ENNReal.ofReal ((trkX2_maxRowReal R N (trkX2_initX ω)) ^ r)
          ∂(sampleLaw N fIn W)
        ≤ ENNReal.ofReal (C * (trkX2_L N) ^ r) := by
  set K : ℝ := trkX2_rowMeanConst C0 m κ with hK
  have hK0 : 0 ≤ K := by
    rw [hK]
    exact trkX2_rowMeanConst_nonneg hC0.le
  have hexp1 : (0 : ℝ) ≤ Real.exp 1 - 1 := by
    have := Real.add_one_le_exp 1
    linarith
  set s0 : ℝ := (Real.exp 1 - 1) * K with hs0def
  have hs0 : 0 ≤ s0 := mul_nonneg hexp1 hK0
  have hNposNat : 0 < N := by omega
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hNposNat
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hR2pos : 0 < R ^ 2 := pow_pos hR 2
  have hlampos : 0 < (N : ℝ) * R ^ 2 := mul_pos hNpos hR2pos
  have hL1 : 1 ≤ trkX2_L N := trkX2_L_ge_one N
  have hLpos : 0 < trkX2_L N := by linarith
  have hlogN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1
  have hlogN_le : Real.log (N : ℝ) ≤ trkX2_L N := trkX2_log_le_L (by omega)
  set u : ℝ := s0 + Real.log (N : ℝ) / ((N : ℝ) * R ^ 2) with hudef
  have hu0 : 0 ≤ u := by
    rw [hudef]
    have : 0 ≤ Real.log (N : ℝ) / ((N : ℝ) * R ^ 2) := div_nonneg hlogN hlampos.le
    linarith
  have hule : u ≤ s0 + trkX2_L N := by
    rw [hudef]
    have hdiv : Real.log (N : ℝ) / ((N : ℝ) * R ^ 2) ≤ Real.log (N : ℝ) := by
      rw [div_le_iff₀ hlampos]
      have : 0 ≤ Real.log (N : ℝ) := hlogN
      have h1 : (1 : ℝ) ≤ (N : ℝ) * R ^ 2 := hlam
      nlinarith
    linarith
  set B : ℝ := s0 + trkX2_L N with hBdef
  have hB1 : 1 ≤ B := by
    rw [hBdef]; linarith
  have hB0 : 0 ≤ B := by linarith
  have hraw := trkX2_maxRowReal_moment_le (C0 := C0) (m := m) (κ := κ)
    (W := W) hW hmass hfm hnn hC0 hm hκ hbound hN hR hr
  refine ⟨(s0 + 1) ^ r + (2 : ℝ) ^ (r - 1) *
      (r * Real.Gamma r + r * (s0 + 1) ^ (r - 1)), ?_, ?_⟩
  · have hspos : 0 < s0 + 1 := by linarith
    have hp1 : 0 < (s0 + 1) ^ r := Real.rpow_pos_of_pos hspos r
    have hgpos : 0 < Real.Gamma r := Real.Gamma_pos_of_pos (by linarith)
    have h2pos : 0 < (2 : ℝ) ^ (r - 1) := Real.rpow_pos_of_pos (by norm_num) _
    have hrpos : 0 < r := by linarith
    have hterm : 0 ≤ r * Real.Gamma r + r * (s0 + 1) ^ (r - 1) := by positivity
    positivity
  · refine hraw.trans ?_
    apply ENNReal.ofReal_le_ofReal
    have hu_le_B : u ≤ B := by
      rw [hBdef]; exact hule
    have hu_r : u ^ r ≤ B ^ r :=
      Real.rpow_le_rpow hu0 hu_le_B (by linarith : 0 ≤ r)
    have hu_rm1 : u ^ (r - 1) ≤ B ^ (r - 1) :=
      Real.rpow_le_rpow hu0 hu_le_B (by linarith : 0 ≤ r - 1)
    have hinv_le : 1 / ((N : ℝ) * R ^ 2) ≤ 1 := by
      rw [div_le_one hlampos]
      exact hlam
    have hinv_r : (1 / ((N : ℝ) * R ^ 2)) ^ r ≤ 1 := by
      have := Real.rpow_le_rpow (by positivity : 0 ≤ 1 / ((N : ℝ) * R ^ 2))
        hinv_le (by linarith : 0 ≤ r)
      simpa using this
    have hinv_1 : (1 / ((N : ℝ) * R ^ 2)) ^ (r - 1) ≤ 1 := by
      have hbase0 : 0 ≤ 1 / ((N : ℝ) * R ^ 2) := by positivity
      have := Real.rpow_le_rpow hbase0 hinv_le (by linarith : 0 ≤ r - 1)
      simpa using this
    have hB_le : B ≤ (s0 + 1) * trkX2_L N := by
      have hB1' : 1 ≤ trkX2_L N := hL1
      nlinarith [hs0]
    have hBr : B ^ r ≤ ((s0 + 1) * trkX2_L N) ^ r :=
      Real.rpow_le_rpow hB0 hB_le (by linarith : 0 ≤ r)
    have hBrm1 : B ^ (r - 1) ≤ ((s0 + 1) * trkX2_L N) ^ (r - 1) :=
      Real.rpow_le_rpow hB0 hB_le (by linarith : 0 ≤ r - 1)
    have hGam : 0 ≤ Real.Gamma r := Real.Gamma_nonneg_of_nonneg (by linarith)
    have h2nn : 0 ≤ (2 : ℝ) ^ (r - 1) := Real.rpow_nonneg (by norm_num) _
    -- bound each term
    have hterm1 : r * ((1 / ((N : ℝ) * R ^ 2)) ^ r * Real.Gamma r) ≤ r * Real.Gamma r := by
      have hGam0 : 0 ≤ Real.Gamma r := hGam
      have hprod : (1 / ((N : ℝ) * R ^ 2)) ^ r * Real.Gamma r ≤ 1 * Real.Gamma r :=
        mul_le_mul_of_nonneg_right hinv_r hGam0
      simpa using mul_le_mul_of_nonneg_left hprod (by linarith : 0 ≤ r)
    have hterm2 : r * B ^ (r - 1) * (1 / ((N : ℝ) * R ^ 2)) ≤ r * B ^ (r - 1) := by
      have hprod : r * B ^ (r - 1) * (1 / ((N : ℝ) * R ^ 2))
          ≤ r * B ^ (r - 1) * 1 :=
        mul_le_mul_of_nonneg_left hinv_le (by positivity)
      simpa using hprod
    have hBr_r : B ^ r = B ^ r := rfl
    have hBrm1_le : B ^ (r - 1) ≤ B ^ r := by
      rcases eq_or_lt_of_le hB1 with h1 | hgt
      · rw [← h1]; simp
      · have hposB : 0 < B := by linarith
        have := Real.rpow_le_rpow_of_exponent_le hB1 (by linarith : r - 1 ≤ r)
        simpa using this
    have hBr_const : B ^ r ≤ (s0 + 1) ^ r * (trkX2_L N) ^ r := by
      calc B ^ r ≤ ((s0 + 1) * trkX2_L N) ^ r := hBr
        _ = (s0 + 1) ^ r * (trkX2_L N) ^ r :=
            Real.mul_rpow (by positivity) hLpos.le
    have hBrm1_const : B ^ (r - 1) ≤ (s0 + 1) ^ (r - 1) * (trkX2_L N) ^ r := by
      calc B ^ (r - 1) ≤ ((s0 + 1) * trkX2_L N) ^ (r - 1) := hBrm1
        _ = (s0 + 1) ^ (r - 1) * (trkX2_L N) ^ (r - 1) :=
            Real.mul_rpow (by positivity) hLpos.le
        _ ≤ (s0 + 1) ^ (r - 1) * (trkX2_L N) ^ r := by
            have hLr : (trkX2_L N) ^ (r - 1) ≤ (trkX2_L N) ^ r := by
              have := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith : r - 1 ≤ r)
              simpa using this
            exact mul_le_mul_of_nonneg_left hLr (Real.rpow_nonneg (by positivity) _)
    have hGamma_le : Real.Gamma r ≤ Real.Gamma r * (trkX2_L N) ^ r := by
      have hLr1 : 1 ≤ (trkX2_L N) ^ r := by
        have := Real.rpow_le_rpow (by norm_num : (0:ℝ) ≤ 1) hL1 (by linarith : 0 ≤ r)
        simpa using this
      nlinarith [hGam]
    -- assemble
    have hEqR : B ^ r = (u ^ r) ∨ True := Or.inr trivial
    have hstep : u ^ r + (2 : ℝ) ^ (r - 1) *
        (r * ((1 / ((N : ℝ) * R ^ 2)) ^ r * Real.Gamma r)
          + r * u ^ (r - 1) * (1 / ((N : ℝ) * R ^ 2)))
        ≤ B ^ r + (2 : ℝ) ^ (r - 1) *
            (r * Real.Gamma r + r * B ^ (r - 1)) := by
      have hinner : r * ((1 / ((N : ℝ) * R ^ 2)) ^ r * Real.Gamma r)
            + r * u ^ (r - 1) * (1 / ((N : ℝ) * R ^ 2))
          ≤ r * Real.Gamma r + r * B ^ (r - 1) := by
        have hterm2' : r * u ^ (r - 1) * (1 / ((N : ℝ) * R ^ 2))
            ≤ r * B ^ (r - 1) := by
          have h1 : 0 ≤ r := by linarith
          have h2 : 0 ≤ u ^ (r - 1) := Real.rpow_nonneg hu0 _
          have hmul : r * u ^ (r - 1) * (1 / ((N : ℝ) * R ^ 2))
              ≤ r * B ^ (r - 1) * 1 := by
            calc r * u ^ (r - 1) * (1 / ((N : ℝ) * R ^ 2))
                ≤ r * B ^ (r - 1) * (1 / ((N : ℝ) * R ^ 2)) := by
                  exact mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hu_rm1 h1) (by positivity)
              _ ≤ r * B ^ (r - 1) * 1 :=
                  mul_le_mul_of_nonneg_left hinv_le (by positivity)
          simpa using hmul
        linarith
      exact add_le_add hu_r (mul_le_mul_of_nonneg_left hinner h2nn)
    have hstep2 : B ^ r + (2 : ℝ) ^ (r - 1) *
        (r * Real.Gamma r + r * B ^ (r - 1))
        ≤ ((s0 + 1) ^ r + (2 : ℝ) ^ (r - 1) *
            (r * Real.Gamma r + r * (s0 + 1) ^ (r - 1))) * (trkX2_L N) ^ r := by
      have hA : B ^ r ≤ (s0 + 1) ^ r * (trkX2_L N) ^ r := hBr_const
      have hB2 : r * Real.Gamma r + r * B ^ (r - 1)
          ≤ (r * Real.Gamma r + r * (s0 + 1) ^ (r - 1)) * (trkX2_L N) ^ r := by
        have h1 : r * Real.Gamma r ≤ (r * Real.Gamma r) * (trkX2_L N) ^ r := by
          have hLr1 : 1 ≤ (trkX2_L N) ^ r := by
            have := Real.rpow_le_rpow (by norm_num : (0:ℝ) ≤ 1) hL1 (by linarith : 0 ≤ r)
            simpa using this
          nlinarith [mul_nonneg (by linarith : 0 ≤ r) hGam]
        have h2 : r * B ^ (r - 1) ≤ (r * (s0 + 1) ^ (r - 1)) * (trkX2_L N) ^ r := by
          have hr0 : 0 ≤ r := by linarith
          have hmul := mul_le_mul_of_nonneg_left hBrm1_const hr0
          simpa [mul_assoc] using hmul
        have hsum := add_le_add h1 h2
        calc r * Real.Gamma r + r * B ^ (r - 1)
            ≤ (r * Real.Gamma r) * (trkX2_L N) ^ r
                + (r * (s0 + 1) ^ (r - 1)) * (trkX2_L N) ^ r := hsum
          _ = (r * Real.Gamma r + r * (s0 + 1) ^ (r - 1)) * (trkX2_L N) ^ r := by ring
      calc B ^ r + (2 : ℝ) ^ (r - 1) * (r * Real.Gamma r + r * B ^ (r - 1))
          ≤ (s0 + 1) ^ r * (trkX2_L N) ^ r
              + (2 : ℝ) ^ (r - 1) *
                ((r * Real.Gamma r + r * (s0 + 1) ^ (r - 1)) * (trkX2_L N) ^ r) :=
            add_le_add hA (mul_le_mul_of_nonneg_left hB2 h2nn)
        _ = ((s0 + 1) ^ r + (2 : ℝ) ^ (r - 1) *
              (r * Real.Gamma r + r * (s0 + 1) ^ (r - 1))) * (trkX2_L N) ^ r := by ring
    have hfin : (s0 + 1) ^ r + (2 : ℝ) ^ (r - 1) *
        (r * Real.Gamma r + r * (s0 + 1) ^ (r - 1))
        = (s0 + 1) ^ r + (2 : ℝ) ^ (r - 1) *
            (r * Real.Gamma r + r * (s0 + 1) ^ (r - 1)) := rfl
    -- rewrite `u` back to the expression in the theorem statement
    have hLHS : u = s0 + Real.log (N : ℝ) / ((N : ℝ) * R ^ 2) := hudef
    calc u ^ r + (2 : ℝ) ^ (r - 1) *
          (r * ((1 / ((N : ℝ) * R ^ 2)) ^ r * Real.Gamma r)
            + r * u ^ (r - 1) * (1 / ((N : ℝ) * R ^ 2)))
        ≤ B ^ r + (2 : ℝ) ^ (r - 1) * (r * Real.Gamma r + r * B ^ (r - 1)) := hstep
      _ ≤ ((s0 + 1) ^ r + (2 : ℝ) ^ (r - 1) *
            (r * Real.Gamma r + r * (s0 + 1) ^ (r - 1))) * (trkX2_L N) ^ r := hstep2

/-- **`L^r` moment bound for the `ℝ≥0∞` maximal row**, in the form used by the
`D_*` assembly. -/
theorem trkX2_maxRow_moment_le_L {fIn : Phase → ℝ} {C0 m κ : ℝ}
    {W : Measure C(ℝ≥0, Pos)} (hW : IsWienerMeasure W)
    (hmass : ∫⁻ z : Phase, ENNReal.ofReal (fIn z) = 1)
    (hfm : Measurable fIn) (hnn : ∀ z : Phase, 0 ≤ fIn z)
    (hC0 : 0 < C0) (hm : 3 < m) (hκ : 0 < κ)
    (hbound : ∀ z : Phase,
      fIn z ≤ C0 * (1 + ‖z.1‖ ^ 2) ^ (-(m / 2)) * Real.exp (-(κ * ‖z.2‖ ^ 2)))
    {N : ℕ} (hN : 2 ≤ N) {R : ℝ} (hR : 0 < R) {r : ℝ} (hr : 1 ≤ r)
    (hlam : 1 ≤ (N : ℝ) * R ^ 2) :
    ∃ C : ℝ, 0 < C ∧
      ∫⁻ ω : Config N × Noise N,
          (trkX2_maxRow R N (trkX2_initX ω)) ^ r ∂(sampleLaw N fIn W)
        ≤ ENNReal.ofReal ((C * trkX2_L N) ^ r) := by
  obtain ⟨C0r, hC0rpos, hraw⟩ := trkX2_maxRowReal_moment_le_L (C0 := C0) (m := m) (κ := κ)
    (W := W) hW hmass hfm hnn hC0 hm hκ hbound hN hR hr hlam
  set C : ℝ := max C0r 1 with hCdef
  have hC1 : 1 ≤ C := le_max_right _ _
  have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one hC1
  have hNposNat : 0 < N := by omega
  have hL1 : 1 ≤ trkX2_L N := trkX2_L_ge_one N
  have hLpos : 0 < trkX2_L N := by linarith
  refine ⟨C, hCpos, ?_⟩
  have hEq : ∀ ω : Config N × Noise N,
      (trkX2_maxRow R N (trkX2_initX ω)) ^ r
        = ENNReal.ofReal ((trkX2_maxRowReal R N (trkX2_initX ω)) ^ r) := by
    intro ω
    rw [trkX2_maxRow_eq_ofReal hNposNat R hR.le]
    exact ENNReal.ofReal_rpow_of_nonneg
      (trkX2_maxRowReal_nonneg (by omega) R _) (by linarith : 0 ≤ r)
  calc ∫⁻ ω : Config N × Noise N,
          (trkX2_maxRow R N (trkX2_initX ω)) ^ r ∂(sampleLaw N fIn W)
      = ∫⁻ ω : Config N × Noise N,
          ENNReal.ofReal ((trkX2_maxRowReal R N (trkX2_initX ω)) ^ r)
          ∂(sampleLaw N fIn W) := lintegral_congr hEq
    _ ≤ ENNReal.ofReal (C0r * (trkX2_L N) ^ r) := hraw
    _ ≤ ENNReal.ofReal ((C * trkX2_L N) ^ r) := by
        apply ENNReal.ofReal_le_ofReal
        have hC0le : C0r ≤ C := le_max_left _ _
        have hCL : C0r * (trkX2_L N) ^ r ≤ C * (trkX2_L N) ^ r :=
          mul_le_mul_of_nonneg_right hC0le (Real.rpow_nonneg hLpos.le r)
        have hCpow : C ≤ C ^ r := by
          rcases eq_or_lt_of_le hC1 with h1 | hgt
          · rw [← h1]; simp
          · have := Real.rpow_le_rpow_of_exponent_le hC1 hr
            simpa using this
        have hmul : C * (trkX2_L N) ^ r ≤ C ^ r * (trkX2_L N) ^ r :=
          mul_le_mul_of_nonneg_right hCpow (Real.rpow_nonneg hLpos.le r)
        have hEqCL : C ^ r * (trkX2_L N) ^ r = (C * trkX2_L N) ^ r :=
          (Real.mul_rpow hCpos.le hLpos.le).symm
        linarith
end VPFPChaos.Tracking.X2
