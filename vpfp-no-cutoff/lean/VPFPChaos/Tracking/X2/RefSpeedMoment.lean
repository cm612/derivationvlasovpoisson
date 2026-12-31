module

public import VPFPChaos.Tracking.X2.RefSpeedTails
public import VPFPChaos.Tracking.X2.TailMoment
public import VPFPChaos.Tracking.X2.DstarAlgebra
public import VPFPChaos.Tracking.X2.DRowMoment

/-!
# X2: the `L^r` moment bound for the maximal reference speed

Using the Gaussian tail of `trkX2_refReal` and the layer-cake lemma
`trkX2_moment_le_of_tail`, this file proves that the measurable majorant
`trkX2_refMajorant` has `L^r` norm at most `C_r log(e+N)` uniformly in `N` and in
the data, and consequently the same bound for `trkX2_refSpeed`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.X2

open CoulombCutoff MeasureTheory ProbabilityTheory Set Classical
open VPFPChaos.Tracking.Interface
open scoped NNReal ENNReal

/-- `N ≤ exp (trkX2_L N)`. -/
lemma trkX2_N_le_exp_L (N : ℕ) : (N : ℝ) ≤ Real.exp (trkX2_L N) := by
  rw [trkX2_L]
  have hpos : 0 < Real.exp 1 + (N : ℝ) := by positivity
  have hlogexp := Real.exp_log hpos
  have hExp1 : 0 < Real.exp 1 := Real.exp_pos 1
  linarith

/-- Elementary absorption: choosing `u0 = K L` with `K ≥ 2B+1` and
`K ≥ 1+(1+log M0)/a` makes the prefactor `N M0 exp (-a u0²)` at most `1`. -/
lemma trkX2_smallness {N : ℕ} {B M0 a K : ℝ}
    (hB : 0 ≤ B) (hM0 : 1 ≤ M0) (ha : 0 < a)
    (hK_B : 2 * B + 1 ≤ K) (hK_log : 1 + (1 + Real.log M0) / a ≤ K) :
    (N : ℝ) * M0 * Real.exp (-(a * (K * trkX2_L N) ^ 2)) ≤ 1 := by
  set L := trkX2_L N with hLdef
  have hL1 : 1 ≤ L := trkX2_L_ge_one N
  have hL0 : 0 ≤ L := by linarith
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hNle : (N : ℝ) ≤ Real.exp L := trkX2_N_le_exp_L N
  have hlogM0 : 0 ≤ Real.log M0 := Real.log_nonneg hM0
  have hM0pos : 0 < M0 := by linarith
  have hK1 : 1 ≤ K := by
    have hfrac : 0 ≤ (1 + Real.log M0) / a := div_nonneg (by linarith) ha.le
    linarith
  have haK2 : 1 + Real.log M0 ≤ a * K ^ 2 := by
    have hK2 : K ≤ K ^ 2 := by nlinarith [hK1]
    have h1 : a * K ≤ a * K ^ 2 := mul_le_mul_of_nonneg_left hK2 ha.le
    have h2 : a * (1 + (1 + Real.log M0) / a) ≤ a * K :=
      mul_le_mul_of_nonneg_left hK_log ha.le
    have h3 : a * (1 + (1 + Real.log M0) / a) = a + (1 + Real.log M0) := by
      field_simp [ha.ne']
    have h4 : 1 + Real.log M0 ≤ a * (1 + (1 + Real.log M0) / a) := by
      rw [h3]; linarith
    linarith
  have hLsq : L ≤ L ^ 2 := by nlinarith [hL1]
  have hAKL : L + Real.log M0 ≤ a * (K * L) ^ 2 := by
    have h1 : a * K ^ 2 * L ≤ a * K ^ 2 * L ^ 2 :=
      mul_le_mul_of_nonneg_left hLsq (mul_nonneg ha.le (sq_nonneg K))
    have h2 : (1 + Real.log M0) * L ≤ (a * K ^ 2) * L :=
      mul_le_mul_of_nonneg_right haK2 hL0
    have h3 : L + Real.log M0 ≤ (1 + Real.log M0) * L := by nlinarith [hL1, hlogM0]
    have h4 : a * K ^ 2 * L ^ 2 = a * (K * L) ^ 2 := by ring
    linarith
  have hexp_le : Real.exp (L - a * (K * L) ^ 2) ≤ Real.exp (-Real.log M0) := by
    apply Real.exp_le_exp.mpr
    linarith
  calc (N : ℝ) * M0 * Real.exp (-(a * (K * L) ^ 2))
      ≤ Real.exp L * M0 * Real.exp (-(a * (K * L) ^ 2)) := by
        gcongr
    _ = M0 * Real.exp (L - a * (K * L) ^ 2) := by
        rw [show Real.exp L * M0 * Real.exp (-(a * (K * L) ^ 2))
          = M0 * (Real.exp L * Real.exp (-(a * (K * L) ^ 2))) by ring]
        rw [← Real.exp_add]
        congr 2
    _ ≤ M0 * Real.exp (-Real.log M0) :=
        mul_le_mul_of_nonneg_left hexp_le hM0pos.le
    _ = 1 := by
        rw [Real.exp_neg, Real.exp_log hM0pos]
        field_simp [hM0pos.ne']

/-- **`L^r` bound for the measurable majorant of the maximal reference speed.** -/
theorem trkX2_refMajorant_rpow_le
    (T C0 m κ : ℝ) (hT : 0 < T) (hm : 3 < m) (hκ : 0 < κ)
    (r : ℝ) (hr : 1 ≤ r) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (N : ℕ) (ν : ℝ), 2 ≤ N → 0 ≤ ν → ν ≤ 1 →
        ∀ (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos)) (E : ℝ → Pos → Pos)
          (γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase),
          IsData T C0 m κ ν fIn W E γ →
          ∫⁻ ω : Config N × Noise N,
              (trkX2_refMajorant C0 T ν (N := N) ω) ^ r ∂(sampleLaw N fIn W)
            ≤ ENNReal.ofReal ((C * trkX2_L N) ^ r) := by
  classical
  obtain ⟨Cw, hCw1, hCwbound⟩ := wiener_osc_tail_uniform
  have hCwpos : 0 < Cw := lt_of_lt_of_le zero_lt_one hCw1
  set B : ℝ := C0 * T with hBdef
  set aVel : ℝ := κ / 32 with haVeldef
  set aOsc : ℝ := 1 / (64 * Cw * T) with haOscdef
  set a : ℝ := min aVel aOsc with hadef
  have haVel : 0 < aVel := by rw [haVeldef]; linarith
  have haOsc : 0 < aOsc := by rw [haOscdef]; positivity
  have ha_pos : 0 < a := by rw [hadef]; exact lt_min haVel haOsc
  set Cvel : ℝ := trkX2_initVelConst C0 m κ with hCveldef
  set M0 : ℝ := max 1 (Cvel + Cw) with hM0def
  have hM0ge1 : 1 ≤ M0 := le_max_left _ _
  set K : ℝ := max (2 * B + 1) (1 + (1 + Real.log M0) / a) with hKdef
  have hK_B : 2 * B + 1 ≤ K := le_max_left _ _
  have hK_log : 1 + (1 + Real.log M0) / a ≤ K := le_max_right _ _
  have hK1 : 1 ≤ K := by
    have hfrac : 0 ≤ (1 + Real.log M0) / a :=
      div_nonneg (by linarith [Real.log_nonneg hM0ge1]) ha_pos.le
    linarith
  have hK0 : 0 ≤ K := by linarith
  set A1 : ℝ := (r + 1) * K ^ r + r * 2 ^ r * K ^ r with hA1def
  set A2 : ℝ := r * (1 / 2) * Real.Gamma (r / 2) * (a / 2) ^ (-(r / 2)) with hA2def
  have hGamma : 0 < Real.Gamma (r / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hA1_nonneg : 0 ≤ A1 := by rw [hA1def]; positivity
  have hA2_nonneg : 0 ≤ A2 := by rw [hA2def]; positivity
  set Cout : ℝ := A1 + A2 + 1 with hCoutdef
  have hCout1 : 1 ≤ Cout := by rw [hCoutdef]; linarith
  have hCout_pos : 0 < Cout := by linarith
  refine ⟨Cout, hCout_pos, ?_⟩
  intro N ν hN2 hν0 hν1 fIn W E γ hdata
  have hN1 : 1 ≤ N := by omega
  have hμ : IsProbabilityMeasure (initialMeasure fIn) :=
    trkX2_initialMeasure_isProb fIn hdata.mass
  have hWprob : IsProbabilityMeasure W := hdata.wiener.isProbabilityMeasure
  have hPprob : IsProbabilityMeasure (sampleLaw N fIn W) := by
    unfold sampleLaw
    infer_instance
  have hC0pos : 0 < C0 := trkX2_C0_pos hdata.nonneg hdata.mass hdata.bound
  have hC0 : 0 ≤ C0 := hC0pos.le
  have hB0 : 0 ≤ B := by rw [hBdef]; exact mul_nonneg hC0 hT.le
  have hCvel0 : 0 ≤ Cvel := by
    rw [hCveldef, trkX2_initVelConst]
    exact mul_nonneg (mul_nonneg hC0 (trkX2_posInt_nonneg m)) (trkX2_velInt_nonneg _)
  have hM0_eq : M0 = Cvel + Cw := by
    rw [hM0def, max_eq_right (by linarith : 1 ≤ Cvel + Cw)]
  set L : ℝ := trkX2_L N with hLdef
  set u0 : ℝ := K * L with hu0def
  have hL1 : 1 ≤ L := trkX2_L_ge_one N
  have hL0 : 0 ≤ L := by linarith
  have hLr1 : 1 ≤ L ^ r := Real.one_le_rpow hL1 (by linarith)
  have hLr0 : 0 ≤ L ^ r := Real.rpow_nonneg hL0 r
  have hu0_1 : 1 ≤ u0 := by
    have hKL : K ≤ K * L := by
      simpa using mul_le_mul_of_nonneg_left hL1 hK0
    rw [hu0def]; linarith
  have hu0_B : 2 * (C0 * T) ≤ u0 := by
    have hKL : K ≤ K * L := by
      simpa using mul_le_mul_of_nonneg_left hL1 hK0
    have hBeq : B = C0 * T := rfl
    rw [hu0def]; linarith
  have hsmall_base := trkX2_smallness (N := N) (B := B) (M0 := M0) (a := a) (K := K)
    hB0 hM0ge1 ha_pos hK_B hK_log
  have hsmall : (N : ℝ) * (Cvel + Cw) *
      Real.exp (-(a * u0 ^ 2)) ≤ 1 := by
    rw [hM0_eq] at hsmall_base
    simpa [u0] using hsmall_base
  have hWtail : ∀ r0 : ℝ, 0 < r0 →
      W {w : C(ℝ≥0, Pos) | r0 ≤ oscSup 0 T.toNNReal w} ≤
        ENNReal.ofReal (Cw * Real.exp (-(r0 ^ 2) / (Cw * T))) := by
    intro r0 hr0
    have h := hCwbound W hdata.wiener 0 T.toNNReal r0
      (Real.toNNReal_pos.mpr hT) hr0
    have hcast : ((T.toNNReal : ℝ≥0) : ℝ) = T := Real.coe_toNNReal T hT.le
    simpa [hcast] using h
  have htail : ∀ u : ℝ, u0 ≤ u →
      (sampleLaw N fIn W) {ω : Config N × Noise N | u ≤ trkX2_refReal C0 T ν ω} ≤
        ENNReal.ofReal (1 * Real.exp (-(a * (u ^ 2 - u0 ^ 2)))) := by
    intro u hu
    have h := trkX2_refReal_tail (N := N) (T := T) (C0 := C0) (m := m) (κ := κ)
      (ν := ν) (fIn := fIn) (W := W) (E := E) (γ := γ) (Cw := Cw)
      hN1 hT hm hκ hν0 hν1 hdata hCw1 hWtail hu0_1 hu0_B hsmall hu
    simpa [a, aVel, aOsc] using h
  have hXnn : ∀ ω : Config N × Noise N, 0 ≤ trkX2_refReal C0 T ν ω :=
    fun ω => trkX2_refReal_nonneg hN1 hC0 hT.le ω
  have hmoment := trkX2_moment_le_of_tail
    (P := sampleLaw N fIn W) (X := trkX2_refReal C0 T ν)
    (trkX2_measurable_refReal C0 T ν).aemeasurable hXnn hr ha_pos hu0_1 zero_le_one htail
  have hu0pow : u0 ^ r = K ^ r * L ^ r := by
    rw [hu0def]
    exact Real.mul_rpow hK0 hL0
  have hEbound_real : (r + 1) * u0 ^ r + 1 *
      (r * 2 ^ r * u0 ^ r + r * (1 / 2) * Real.Gamma (r / 2) *
        (a / 2) ^ (-(r / 2))) ≤ (Cout * L) ^ r := by
    have hExpr : (r + 1) * u0 ^ r + 1 *
        (r * 2 ^ r * u0 ^ r + r * (1 / 2) * Real.Gamma (r / 2) *
          (a / 2) ^ (-(r / 2))) = A1 * L ^ r + A2 := by
      rw [hu0pow, hA1def, hA2def]
      ring
    rw [hExpr]
    have hA2le : A2 ≤ A2 * L ^ r := by
      simpa using mul_le_mul_of_nonneg_left hLr1 hA2_nonneg
    have h1 : A1 * L ^ r + A2 ≤ (A1 + A2) * L ^ r := by
      nlinarith [hA2le]
    have h2 : (A1 + A2) * L ^ r ≤ Cout * L ^ r := by
      apply mul_le_mul_of_nonneg_right _ hLr0
      rw [hCoutdef]; linarith
    have hCout_r : Cout ≤ Cout ^ r := by
      have := Real.rpow_le_rpow_of_exponent_le hCout1 hr
      simpa using this
    have h3 : Cout * L ^ r ≤ Cout ^ r * L ^ r :=
      mul_le_mul_of_nonneg_right hCout_r hLr0
    have h4 : Cout ^ r * L ^ r = (Cout * L) ^ r :=
      (Real.mul_rpow hCout_pos.le hL0).symm
    linarith
  have hcongr : (fun ω : Config N × Noise N =>
        (trkX2_refMajorant C0 T ν ω) ^ r) =
      fun ω => ENNReal.ofReal ((trkX2_refReal C0 T ν ω) ^ r) := by
    funext ω
    rw [trkX2_refMajorant, ENNReal.ofReal_rpow_of_nonneg (hXnn ω) (by linarith)]
  rw [hcongr]
  exact hmoment.trans (ENNReal.ofReal_le_ofReal hEbound_real)

/-- **Maximal reference-speed `L^r` bound.** For every finite `r ≥ 1` there is `C > 0` such
that `||sup_{i,t≤T} |gamma_i(t).2|||_{L^r} ≤ C log(e+N)` uniformly over the data. -/
theorem trkX2_refSpeed_lpNorm_le
    (T C0 m κ : ℝ) (hT : 0 < T) (hm : 3 < m) (hκ : 0 < κ)
    (r : ℝ) (hr : 1 ≤ r) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (N : ℕ) (ν : ℝ), 2 ≤ N → 0 ≤ ν → ν ≤ 1 →
        ∀ (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos)) (E : ℝ → Pos → Pos)
          (γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase),
          IsData T C0 m κ ν fIn W E γ →
          lpNorm (sampleLaw N fIn W) r (trkX2_refSpeed T γ) ≤
            ENNReal.ofReal (C * trkX2_L N) := by
  obtain ⟨C, hC, hCbound⟩ := trkX2_refMajorant_rpow_le T C0 m κ hT hm hκ r hr
  refine ⟨C, hC, ?_⟩
  intro N ν hN2 hν0 hν1 fIn W E γ hdata
  have hN1 : 1 ≤ N := by omega
  have hL1 : 1 ≤ trkX2_L N := trkX2_L_ge_one N
  have hB : 0 ≤ C * trkX2_L N := mul_nonneg hC.le (by linarith)
  have hmaj : trkX2_refSpeed T γ ≤ᵐ[sampleLaw N fIn W]
      trkX2_refMajorant C0 T ν (N := N) :=
    trkX2_refSpeed_le_majorant hdata
  exact trkX2_lpNorm_le_of_majorant (P := sampleLaw N fIn W) hr
    (trkX2_measurable_refMajorant C0 T ν) hmaj hB
    (hCbound N ν hN2 hν0 hν1 fIn W E γ hdata)

/-- Membership in `InRange` forces `ν ≥ 0`. -/
lemma trkX2_inRange_nonneg {L0 ν : ℝ} {N : ℕ} (hN : 2 ≤ N) (h : InRange L0 ν N) :
    0 ≤ ν := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hbase : 0 < (N : ℝ) ^ (-(2 / 3 : ℝ)) := Real.rpow_pos_of_pos hNpos _
  have hexp : 0 < Real.exp (L0 * Real.log (Real.exp 1 + (N : ℝ)) ^ (1 / 3 : ℝ)) :=
    Real.exp_pos _
  exact le_trans (mul_nonneg hbase.le hexp.le) h.1

/-- `InRange` version of the majorant `L^r` bound. -/
theorem trkX2_refMajorant_rpow_le_inRange
    (T C0 m κ L0 : ℝ) (hT : 0 < T) (hm : 3 < m) (hκ : 0 < κ)
    (r : ℝ) (hr : 1 ≤ r) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (N : ℕ) (ν : ℝ), 2 ≤ N → InRange L0 ν N →
        ∀ (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos)) (E : ℝ → Pos → Pos)
          (γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase),
          IsData T C0 m κ ν fIn W E γ →
          ∫⁻ ω : Config N × Noise N,
              (trkX2_refMajorant C0 T ν (N := N) ω) ^ r ∂(sampleLaw N fIn W)
            ≤ ENNReal.ofReal ((C * trkX2_L N) ^ r) := by
  obtain ⟨C, hC, H⟩ := trkX2_refMajorant_rpow_le T C0 m κ hT hm hκ r hr
  refine ⟨C, hC, fun N ν hN2 hRange fIn W E γ hdata => ?_⟩
  exact H N ν hN2 (trkX2_inRange_nonneg hN2 hRange) hRange.2 fIn W E γ hdata

/-- `InRange` version of the maximal reference-speed `L^r` bound. -/
theorem trkX2_refSpeed_lpNorm_le_inRange
    (T C0 m κ L0 : ℝ) (hT : 0 < T) (hm : 3 < m) (hκ : 0 < κ)
    (r : ℝ) (hr : 1 ≤ r) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (N : ℕ) (ν : ℝ), 2 ≤ N → InRange L0 ν N →
        ∀ (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos)) (E : ℝ → Pos → Pos)
          (γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase),
          IsData T C0 m κ ν fIn W E γ →
          lpNorm (sampleLaw N fIn W) r (trkX2_refSpeed T γ) ≤
            ENNReal.ofReal (C * trkX2_L N) := by
  obtain ⟨C, hC, H⟩ := trkX2_refSpeed_lpNorm_le T C0 m κ hT hm hκ r hr
  refine ⟨C, hC, fun N ν hN2 hRange fIn W E γ hdata => ?_⟩
  exact H N ν hN2 (trkX2_inRange_nonneg hN2 hRange) hRange.2 fIn W E γ hdata


end VPFPChaos.Tracking.X2
