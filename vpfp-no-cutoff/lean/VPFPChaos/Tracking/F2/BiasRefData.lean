module

public import VPFPChaos.Tracking.Interface.F2
public import VPFPChaos.Tracking.RefData
public import VPFPChaos.Tracking.F2.Bias
public import VPFPChaos.Tracking.S3.Compare
public import VPFPChaos.Tracking.S2.SpatialDensityBasic
public import VPFPChaos.Tracking.S1.PosExistence
public import Mathlib.MeasureTheory.Measure.Map

/-!
# F2 bias compatibility with `trkP3_RefData`

The frozen F2 bias proof `F2/Bias.lean : trkF2_bias_bound` uses `IsData.field_eq`.
For the P3 replacement `trkP3_RefData`, the only defect information is
`‖K * ρ_t - E_t‖ ≤ C₀' N^{-1/3}`.  Here we prove the analogous bias bound:

* the reference law of a `RefData` datum is dominated by `M • volume` with `M`
  depending only on `T, C₀, m, κ` (via the S2 spatial-density theorem and
  uniqueness of the smooth reference flow);
* consequently, for `c = n/N`,
  `‖c • (K_a * ρ_t) - E_t‖ ≤ (Cbase + C₀') a`
  with an explicit constant `Cbase = 4 π M + max C₀ 0 + 1` independent of `C₀'`.

This shows that the F2 bias conjunct is compatible with the P3 repair once the
constant is allowed to depend on `C₀'` (equivalently, `∀ C₀' > 0` precedes the
existential `∃ C`), and isolates the exact `C₀'`-dependence.

Main declarations: `trkP3_RefData_s2Field`,
`trkP3_RefData_eq_refPath`, `trkP3_rho_dominated_refData`,
`trkF2_N_rpow_one_third_le_a`, `trkF2_bias_bound_refData`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.F2

open CoulombCutoff MeasureTheory Set
open VPFPChaos Tracking Interface
open scoped NNReal ENNReal

/-- A `trkP3_RefData` field is an `S2` field datum: bounded, spatially Lipschitz,
continuous in `x` and measurable in time. -/
lemma trkP3_RefData_s2Field {T C₀ m κ ν C₀' : ℝ} {N : ℕ}
    {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hD : trkP3_RefData T C₀ m κ ν C₀' N fIn W E γ) :
    S2.trkS2_FieldData T C₀ E where
  bounded := hD.field_le
  lip := hD.field_lip
  cont t _ := (trkP3_RefData_field_contDiff_x hD t).continuous
  meas x := hD.E_smooth.continuous.measurable.comp
    (measurable_id.prodMk (measurable_const : Measurable fun _ : ℝ => x))

/-- For a `RefData` datum, the reference path `γ` agrees almost surely with the
canonical `S2` reference path of the same smooth field `E`. -/
lemma trkP3_RefData_eq_refPath {T C₀ m κ ν C₀' : ℝ} {N : ℕ}
    {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hT : 0 < T) (hD : trkP3_RefData T C₀ m κ ν C₀' N fIn W E γ)
    (hν0 : 0 ≤ ν) :
    ∀ᵐ p ∂(oneLaw fIn W), ∀ u ∈ Icc (0 : ℝ) T,
      γ p u = S3.trkS3_refPath (trkP3_RefData_s2Field hD) hT.le hν0 p.2 p.1 u := by
  let hField : S2.trkS2_FieldData T C₀ E := trkP3_RefData_s2Field hD
  have hzeroW : ∀ᵐ w ∂W, noiseAt w 0 = 0 := by
    filter_upwards [wiener_ae_zero hD.wiener] with w hw
    simpa [noiseAt] using hw
  have hzero : ∀ᵐ p ∂(oneLaw fIn W), noiseAt p.2 0 = 0 :=
    (Measure.quasiMeasurePreserving_snd (μ := initialMeasure fIn) (ν := W)).ae hzeroW
  filter_upwards [hzero, hD.solves] with p hpzero hpRef
  intro u hu
  have h₁ : trkS2IsRefFrom ν E 0 T p.1 p.2 (γ p) :=
    S3.trkS3_isRef_to_refFrom hT.le hpRef hpzero
  have h₂ : trkS2IsRefFrom ν E 0 T p.1 p.2
      (S3.trkS3_refPath hField hT.le hν0 p.2 p.1) :=
    S3.trkS3_isRef_to_refFrom hT.le
      (S3.trkS3_refPath_isRef hField hT.le hν0 p.2 p.1 hpzero) hpzero
  obtain ⟨L, M, hFB⟩ :=
    S2.trkS2_refField_fieldBound hT.le hν0 hField p.2 (le_refl 0) hT.le
  exact S2.trkS2_refFrom_unique hFB hT.le (le_refl 0) hT.le (le_refl T) h₁ h₂ u hu

/-- The spatial law of a `RefData` reference process equals the law of the
canonical `S2` reference path evaluated at time `t`. -/
lemma trkP3_RefData_rho_eq_refPathLaw {T C₀ m κ ν C₀' : ℝ} {N : ℕ}
    {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hT : 0 < T) (hD : trkP3_RefData T C₀ m κ ν C₀' N fIn W E γ)
    (hν0 : 0 ≤ ν) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
    trkP3_rho fIn W γ t =
      trkS3_rho fIn W
        (fun p u => S3.trkS3_refPath (trkP3_RefData_s2Field hD) hT.le hν0 p.2 p.1 u) t := by
  unfold trkP3_rho trkS3_rho
  refine Measure.map_congr ?_
  filter_upwards [trkP3_RefData_eq_refPath hT hD hν0] with p hp
  exact congrArg (fun q : Phase => q.1) (hp t ht)

set_option maxHeartbeats 800000 in
/-- **Spatial density bound for `RefData`**: the law of the reference position is
dominated by `M₀ • volume`, uniformly in `ν`, `C₀'`, `N`, the data and `t`, with `M₀`
depending only on `T, C₀, m, κ`. -/
theorem trkP3_rho_dominated_refData {T C₀ m κ : ℝ}
    (hT : 0 < T) (hm : 3 < m) (hκ : 0 < κ) :
    ∃ M₀ : ℝ, 0 < M₀ ∧
      ∀ (ν : ℝ), 0 ≤ ν → ν ≤ 1 →
        ∀ (C₀' : ℝ) (N : ℕ) (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos))
          (E : ℝ → Pos → Pos) (γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase),
          trkP3_RefData T C₀ m κ ν C₀' N fIn W E γ →
          ∀ t ∈ Icc (0 : ℝ) T,
            trkP3_rho fIn W γ t ≤ ENNReal.ofReal M₀ • (volume : Measure Pos) := by
  classical
  obtain ⟨M₀, hM₀pos, hM₀⟩ := S2.trkS2_all.2.2 T C₀ m κ hT hm hκ
  refine ⟨M₀, hM₀pos, ?_⟩
  intro ν hν0 hν1 C₀' N fIn W E γ hD t ht
  let hField : S2.trkS2_FieldData T C₀ E := trkP3_RefData_s2Field hD
  let Φ : C(ℝ≥0, Pos) → ℝ → ℝ → Phase → Phase :=
    S2.trkS2_flowMap hField hT.le hν0
  have hΦeq : trkS2FlowEq ν E T Φ :=
    S2.trkS2_flowMap_flowEq hField hT.le hν0
  have hInitProb : IsProbabilityMeasure (initialMeasure fIn) :=
    S1.trkS1_isProbabilityMeasure_initialMeasure fIn hD.mass
  have hWProb : IsProbabilityMeasure W := hD.wiener.isProbabilityMeasure
  have hOneProb : IsProbabilityMeasure (oneLaw fIn W) := by
    unfold oneLaw
    infer_instance
  have hcont := S3.trkS3_refPath_continuous_eval hField hT.le hν0 hν1 ht
  have hswap : Measurable (fun p : Phase × C(ℝ≥0, Pos) => (p.2, p.1)) :=
    measurable_snd.prodMk measurable_fst
  have hswapC : Continuous (fun p : Phase × C(ℝ≥0, Pos) => (p.2, p.1)) :=
    continuous_snd.prodMk continuous_fst
  let Xf : Phase × C(ℝ≥0, Pos) → Pos := fun p =>
    (S3.trkS3_refPath hField hT.le hν0 p.2 p.1 t).1
  have hXmeas : Measurable Xf := by
    have h1 : Continuous (fun q : C(ℝ≥0, Pos) × Phase =>
        (S3.trkS3_refPath hField hT.le hν0 q.1 q.2 t).1) :=
      continuous_fst.comp hcont
    exact (h1.comp hswapC).measurable
  have hEcd : ∀ r ∈ Icc (0 : ℝ) T, ContDiff ℝ 1 (fun x : Pos => E r x) := fun r _ =>
    (trkP3_RefData_field_contDiff_x hD r).of_le (by simp)
  have hfIn_bound : ∀ z : Phase, fIn z ≤ C₀ * trkS2_weight m κ z := by
    intro z
    simpa [trkS2_weight, mul_assoc] using hD.bound z
  rw [trkP3_RefData_rho_eq_refPathLaw hT hD hν0 t ht]
  unfold trkS3_rho
  rw [Measure.le_iff]
  intro A hA
  rw [smul_apply, smul_eq_mul]
  have hXpre : MeasurableSet (Xf ⁻¹' A) := hXmeas hA
  rw [show (oneLaw fIn W).map (fun p =>
      (S3.trkS3_refPath hField hT.le hν0 p.2 p.1 t).1) = (oneLaw fIn W).map Xf
      from rfl]
  rw [Measure.map_apply hXmeas hA]
  have hprod : (oneLaw fIn W) (Xf ⁻¹' A) =
      ∫⁻ w : C(ℝ≥0, Pos), (initialMeasure fIn)
        {z0 : Phase | Xf (z0, w) ∈ A} ∂W := by
    unfold oneLaw
    rw [Measure.prod_apply_symm (s := Xf ⁻¹' A) hXpre]
    rfl
  rw [hprod]
  have hsection : ∀ w : C(ℝ≥0, Pos),
      (initialMeasure fIn) {z0 : Phase | Xf (z0, w) ∈ A} =
        trkS2_spatialImage Φ w 0 t fIn A := by
    intro w
    have hEqAll : ∀ z0 : Phase,
        S3.trkS3_refPath hField hT.le hν0 w z0 t = Φ w 0 t z0 := by
      intro z0
      exact S3.trkS3_refPath_eq_flowMap hField hT.le hν0 w z0 ht
    have hset : {z0 : Phase | Xf (z0, w) ∈ A} =
        {z0 : Phase | (Φ w 0 t z0).1 ∈ A} := by
      ext z0
      simp only [Set.mem_ofPred_eq, Xf]
      rw [hEqAll z0]
    rw [hset]
    have hslice : Measurable (fun z0 : Phase =>
        (S3.trkS3_refPath hField hT.le hν0 w z0 t).1) := by
      have h1 : Continuous (fun q : C(ℝ≥0, Pos) × Phase =>
          (S3.trkS3_refPath hField hT.le hν0 q.1 q.2 t).1) :=
        continuous_fst.comp hcont
      have hpair : Continuous (fun z0 : Phase => (w, z0)) :=
        (continuous_const : Continuous fun _ : Phase => w).prodMk
          (continuous_id : Continuous fun z0 : Phase => z0)
      exact (h1.comp hpair).measurable
    have hPhiMeas : Measurable (fun z0 : Phase => (Φ w 0 t z0).1) := by
      have hEqFun : (fun z0 : Phase =>
          (S3.trkS3_refPath hField hT.le hν0 w z0 t).1) =
          fun z0 : Phase => (Φ w 0 t z0).1 := by
        funext z0
        rw [hEqAll z0]
      rw [← hEqFun]
      exact hslice
    unfold trkS2_spatialImage initialMeasure
    rw [Measure.map_apply hPhiMeas hA]
    rfl
  have hterm : ∀ w : C(ℝ≥0, Pos),
      (initialMeasure fIn) {z0 : Phase | Xf (z0, w) ∈ A} ≤
        ENNReal.ofReal M₀ * volume A := by
    intro w
    rw [hsection w]
    have hdens := hM₀ ν hν0 hν1 E hField.bounded hField.lip hEcd hField.meas
      fIn hD.measurable hD.nonneg hfIn_bound Φ hΦeq w 0 t (le_refl 0) ht.1 ht.2
    exact (Measure.le_iff.mp (S3.trkS3_measure_le_of_densityMass hM₀pos.le hdens)) A hA
  calc ∫⁻ w : C(ℝ≥0, Pos), (initialMeasure fIn)
        {z0 : Phase | Xf (z0, w) ∈ A} ∂W
      ≤ ∫⁻ w : C(ℝ≥0, Pos), ENNReal.ofReal M₀ * volume A ∂W :=
        lintegral_mono hterm
    _ = ENNReal.ofReal M₀ * volume A := by
        rw [lintegral_const]
        simp

/-- `N^{-1/3} ≤ a = (L² / N)^{1/3}` for `N ≥ 2`. -/
lemma trkF2_N_rpow_one_third_le_a (N : ℕ) (hN : 2 ≤ N) :
    (N : ℝ) ^ (-(1 / 3 : ℝ)) ≤ trkF1_a N := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hbase : (1 : ℝ) / (N : ℝ) ≤ (trkF1_L N) ^ 2 / (N : ℝ) :=
    div_le_div_of_nonneg_right (one_le_pow₀ (trkF2_L_ge_one N)) hNpos.le
  have hpow : ((1 : ℝ) / (N : ℝ)) ^ (1 / 3 : ℝ) ≤ trkF1_a N := by
    unfold trkF1_a
    exact Real.rpow_le_rpow (by positivity) hbase (by norm_num)
  have hinv : ((1 : ℝ) / (N : ℝ)) ^ (1 / 3 : ℝ) =
      (N : ℝ) ^ (-(1 / 3 : ℝ)) := by
    rw [one_div, Real.inv_rpow hNpos.le, Real.rpow_neg hNpos.le]
  rwa [hinv] at hpow

/-- **F2 bias estimate for `RefData`**: the defect term `C₀' N^{-1/3}` contributes
at most `C₀' a`, so the response bias holds with constant `Cbase + C₀'`, where
`Cbase = 4 π M + max C₀ 0 + 1` is independent of `C₀'`. -/
theorem trkF2_bias_bound_refData
    (T C0 m κ : ℝ) (hT : 0 < T) (hm : 3 < m) (hκ : 0 < κ)
    (φ : Pos → ℝ) (hφ : trkF1_Mollifier φ) (M0 : ℝ) (_hM0 : 0 < M0) :
    ∃ Cbase : ℝ, 0 < Cbase ∧
      ∀ (b : ℝ), 0 < b → ∃ L0 : ℝ, 0 < L0 ∧
        ∀ (N : ℕ) (ν : ℝ), 2 ≤ N → InRange L0 ν N →
          ∀ (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos)) (E : ℝ → Pos → Pos)
            (γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase),
            ∀ (C₀' : ℝ), 0 < C₀' →
              trkP3_RefData T C0 m κ ν C₀' N fIn W E γ →
              ∀ (n : ℕ), (N : ℝ) - (N : ℝ) ^ (1 / 3 : ℝ) ≤ (n : ℝ) →
                (n : ℝ) ≤ (N : ℝ) →
                ∀ t ∈ Icc (0 : ℝ) T, ∀ y : Pos,
                  ‖((n : ℝ) / (N : ℝ)) •
                      trkF2_KaRho φ (trkF1_a N) fIn W γ t y - E t y‖ ≤
                    (Cbase + C₀') * trkF1_a N := by
  have hφA : trkA1_Mollifier φ := trkF2_A1_mollifier hφ
  obtain ⟨M, hMpos, hdomRef⟩ := trkP3_rho_dominated_refData hT hm hκ
  refine ⟨4 * Real.pi * M + max C0 0 + 1, by positivity, ?_⟩
  intro b _hb
  refine ⟨1, one_pos, ?_⟩
  intro N ν hN hRange fIn W E γ C₀' hC₀' hD n hn hnN t ht y
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hν0 : 0 ≤ ν := by
    have hpos : 0 < (N : ℝ) ^ (-(2 / 3 : ℝ)) *
        Real.exp ((1 : ℝ) * Real.log (Real.exp 1 + (N : ℝ)) ^ (1 / 3 : ℝ)) := by
      positivity
    exact le_trans hpos.le hRange.1
  have hν1 : ν ≤ 1 := hRange.2
  let ρ : Measure Pos := trkF2_rho fIn W γ t
  have hInitProb : IsProbabilityMeasure (initialMeasure fIn) :=
    S1.trkS1_isProbabilityMeasure_initialMeasure fIn hD.mass
  have hWProb : IsProbabilityMeasure W := hD.wiener.isProbabilityMeasure
  have : IsProbabilityMeasure ρ := by
    unfold ρ trkF2_rho oneLaw
    infer_instance
  have hρdom : ρ ≤ ENNReal.ofReal M • (volume : Measure Pos) := by
    have h := hdomRef ν hν0 hν1 C₀' N fIn W E γ hD t ht
    simpa [ρ, trkF2_rho, trkP3_rho] using h
  have ha : 0 < trkF1_a N := trkF2_a_pos N hN
  have hAint : Integrable (fun x : Pos => trkA1_A φ (trkF1_a N) (y - x)) ρ :=
    trkF2_integrable_A hφA ha hMpos hρdom y
  have hkCint : Integrable (fun x : Pos => kC (y - x)) ρ :=
    trkF2_integrable_kC hMpos hρdom y
  have hAbound :
      ‖∫ x, trkA1_A φ (trkF1_a N) (y - x) ∂ρ‖ ≤
        4 * Real.pi * M * trkF1_a N :=
    trkF2_integral_A_bound hφA ha hMpos hρdom y
  have hKaeq : trkF2_KaRho φ (trkF1_a N) fIn W γ t y =
      (∫ x, kC (y - x) ∂ρ) -
        ∫ x, trkA1_A φ (trkF1_a N) (y - x) ∂ρ := by
    unfold trkF2_KaRho
    have hpt : ∀ x : Pos, trkF1_Ka φ (trkF1_a N) (y - x) =
        kC (y - x) - trkA1_A φ (trkF1_a N) (y - x) := by
      intro x
      rw [trkF2_Ka_eq_A1]
      unfold trkA1_A
      abel
    calc (∫ x, trkF1_Ka φ (trkF1_a N) (y - x) ∂ρ)
        = ∫ x, (kC (y - x) -
            trkA1_A φ (trkF1_a N) (y - x)) ∂ρ :=
          integral_congr_ae (Filter.Eventually.of_forall hpt)
      _ = ∫ x, kC (y - x) ∂ρ -
            ∫ x, trkA1_A φ (trkF1_a N) (y - x) ∂ρ :=
          integral_sub hkCint hAint
  have hconv : (∫ x : Pos, kC (y - x) ∂ρ) =
      trkP3_conv (trkP3_rho fIn W γ t) y := by
    unfold ρ trkP3_conv trkP3_rho trkF2_rho
    rfl
  have hDef := hD.defect t ht y
  have hKa_bound :
      ‖trkF2_KaRho φ (trkF1_a N) fIn W γ t y - E t y‖ ≤
        4 * Real.pi * M * trkF1_a N + C₀' * (N : ℝ) ^ (-(1 / 3 : ℝ)) := by
    have hsplit : trkF2_KaRho φ (trkF1_a N) fIn W γ t y - E t y =
        -(∫ x, trkA1_A φ (trkF1_a N) (y - x) ∂ρ) -
          (E t y - trkP3_conv (trkP3_rho fIn W γ t) y) := by
      rw [hKaeq, hconv]
      abel
    rw [hsplit]
    have h1 : ‖-(∫ x, trkA1_A φ (trkF1_a N) (y - x) ∂ρ) -
          (E t y - trkP3_conv (trkP3_rho fIn W γ t) y)‖ ≤
        ‖∫ x, trkA1_A φ (trkF1_a N) (y - x) ∂ρ‖ +
          ‖trkP3_conv (trkP3_rho fIn W γ t) y - E t y‖ := by
      have htri := norm_sub_le
        (-(∫ x, trkA1_A φ (trkF1_a N) (y - x) ∂ρ))
        (E t y - trkP3_conv (trkP3_rho fIn W γ t) y)
      simpa [norm_neg, norm_sub_rev] using htri
    exact h1.trans (add_le_add hAbound hDef)
  let c : ℝ := (n : ℝ) / (N : ℝ)
  have hNrpow_le : (N : ℝ) ^ (1 / 3 : ℝ) ≤ (N : ℝ) := by
    have h := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num : (1 / 3 : ℝ) ≤ 1)
    simpa [Real.rpow_one] using h
  have hn0 : 0 ≤ (n : ℝ) := by
    have : (0 : ℝ) ≤ (N : ℝ) - (N : ℝ) ^ (1 / 3 : ℝ) := by linarith
    exact le_trans this hn
  have hc0 : 0 ≤ c := div_nonneg hn0 hNpos.le
  have hc1 : c ≤ 1 := by
    rw [show c = (n : ℝ) / (N : ℝ) from rfl, div_le_one hNpos]
    exact hnN
  have hc_abs : |c| ≤ 1 := by
    rw [abs_of_nonneg hc0]
    exact hc1
  have hcsub_abs : |c - 1| ≤ (N : ℝ) ^ (-(2 / 3 : ℝ)) := by
    have hcsub : c - 1 ≤ 0 := by linarith
    rw [abs_of_nonpos hcsub]
    have hnum : (N : ℝ) - (n : ℝ) ≤ (N : ℝ) ^ (1 / 3 : ℝ) := by linarith
    have hdiv : ((N : ℝ) - (n : ℝ)) / (N : ℝ) ≤
        (N : ℝ) ^ (1 / 3 : ℝ) / (N : ℝ) :=
      div_le_div_of_nonneg_right hnum hNpos.le
    have heq : -(c - 1) = ((N : ℝ) - (n : ℝ)) / (N : ℝ) := by
      dsimp [c]
      field_simp [hNpos.ne']
      ring
    rw [heq]
    refine hdiv.trans ?_
    have hinv : (N : ℝ)⁻¹ = (N : ℝ) ^ (-(1 : ℝ)) := by
      rw [Real.rpow_neg hNpos.le, Real.rpow_one]
    have hpow_eq : (N : ℝ) ^ (1 / 3 : ℝ) / (N : ℝ) =
        (N : ℝ) ^ (-(2 / 3 : ℝ)) := by
      calc (N : ℝ) ^ (1 / 3 : ℝ) / (N : ℝ)
          = (N : ℝ) ^ (1 / 3 : ℝ) * (N : ℝ)⁻¹ := by rw [div_eq_mul_inv]
        _ = (N : ℝ) ^ (1 / 3 : ℝ) * (N : ℝ) ^ (-(1 : ℝ)) := by rw [hinv]
        _ = (N : ℝ) ^ (1 / 3 + -(1 : ℝ)) := by rw [← Real.rpow_add hNpos]
        _ = (N : ℝ) ^ (-(2 / 3 : ℝ)) := by congr 1; norm_num
    exact le_of_eq hpow_eq
  have hsplit : c • trkF2_KaRho φ (trkF1_a N) fIn W γ t y - E t y =
      c • (trkF2_KaRho φ (trkF1_a N) fIn W γ t y - E t y) +
        (c - 1) • E t y := by
    rw [smul_sub, sub_smul, one_smul]
    abel
  have hEnorm : ‖E t y‖ ≤ max C0 0 :=
    (hD.field_le t ht y).trans (le_max_left _ _)
  have hmax0 : 0 ≤ max C0 0 := le_max_right _ _
  have hNpow_le_a := trkF2_N_rpow_le_a N hN
  have hNthird_le_a := trkF2_N_rpow_one_third_le_a N hN
  have hC₀'nn : 0 ≤ C₀' := hC₀'.le
  have h4M : 0 ≤ 4 * Real.pi * M := by positivity
  rw [hsplit]
  calc ‖c • (trkF2_KaRho φ (trkF1_a N) fIn W γ t y - E t y) +
        (c - 1) • E t y‖
      ≤ ‖c • (trkF2_KaRho φ (trkF1_a N) fIn W γ t y - E t y)‖ +
          ‖(c - 1) • E t y‖ := norm_add_le _ _
    _ = |c| * ‖trkF2_KaRho φ (trkF1_a N) fIn W γ t y - E t y‖ +
          |c - 1| * ‖E t y‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ 1 * (4 * Real.pi * M * trkF1_a N +
          C₀' * (N : ℝ) ^ (-(1 / 3 : ℝ))) +
          (N : ℝ) ^ (-(2 / 3 : ℝ)) * max C0 0 := by
        refine add_le_add ?_ ?_
        · exact mul_le_mul hc_abs hKa_bound (norm_nonneg _) zero_le_one
        · exact mul_le_mul hcsub_abs hEnorm (norm_nonneg _) (Real.rpow_nonneg hNpos.le _)
    _ = 4 * Real.pi * M * trkF1_a N +
          C₀' * (N : ℝ) ^ (-(1 / 3 : ℝ)) +
          (N : ℝ) ^ (-(2 / 3 : ℝ)) * max C0 0 := by ring
    _ ≤ 4 * Real.pi * M * trkF1_a N + C₀' * trkF1_a N +
          max C0 0 * trkF1_a N := by
        have h1 : C₀' * (N : ℝ) ^ (-(1 / 3 : ℝ)) ≤ C₀' * trkF1_a N :=
          mul_le_mul_of_nonneg_left hNthird_le_a hC₀'nn
        have h2 : (N : ℝ) ^ (-(2 / 3 : ℝ)) * max C0 0 ≤
            max C0 0 * trkF1_a N := by
          have h := mul_le_mul_of_nonneg_left hNpow_le_a hmax0
          calc (N : ℝ) ^ (-(2 / 3 : ℝ)) * max C0 0
              = max C0 0 * (N : ℝ) ^ (-(2 / 3 : ℝ)) := by ring
            _ ≤ max C0 0 * trkF1_a N := h
            _ = max C0 0 * trkF1_a N := rfl
        nlinarith [h1, h2]
    _ = (4 * Real.pi * M + max C0 0 + C₀') * trkF1_a N := by ring
    _ ≤ (4 * Real.pi * M + max C0 0 + 1 + C₀') * trkF1_a N := by
        refine mul_le_mul_of_nonneg_right ?_ ha.le
        linarith

/-- The same bias estimate in the quantifier order of the minimal repair: `∀ C₀' > 0`
comes before `∃ C > 0`, so the constant may depend on `C₀'`. -/
theorem trkF2_bias_bound_refData_repaired
    (T C0 m κ : ℝ) (hT : 0 < T) (hm : 3 < m) (hκ : 0 < κ)
    (φ : Pos → ℝ) (hφ : trkF1_Mollifier φ) (M0 : ℝ) (hM0 : 0 < M0) :
    ∀ (C₀' : ℝ), 0 < C₀' →
      ∃ C : ℝ, 0 < C ∧
        ∀ (b : ℝ), 0 < b → ∃ L0 : ℝ, 0 < L0 ∧
          ∀ (N : ℕ) (ν : ℝ), 2 ≤ N → InRange L0 ν N →
            ∀ (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos)) (E : ℝ → Pos → Pos)
              (γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase),
              trkP3_RefData T C0 m κ ν C₀' N fIn W E γ →
              ∀ (n : ℕ), (N : ℝ) - (N : ℝ) ^ (1 / 3 : ℝ) ≤ (n : ℝ) →
                (n : ℝ) ≤ (N : ℝ) →
                ∀ t ∈ Icc (0 : ℝ) T, ∀ y : Pos,
                  ‖((n : ℝ) / (N : ℝ)) •
                      trkF2_KaRho φ (trkF1_a N) fIn W γ t y - E t y‖ ≤
                    C * trkF1_a N := by
  intro C₀' hC₀'
  obtain ⟨Cbase, hCbase, hbound⟩ := trkF2_bias_bound_refData T C0 m κ hT hm hκ φ hφ M0 hM0
  refine ⟨Cbase + C₀', add_pos hCbase hC₀', ?_⟩
  intro b hb
  obtain ⟨L0, hL0, hL0bound⟩ := hbound b hb
  refine ⟨L0, hL0, ?_⟩
  intro N ν hN hRange fIn W E γ hD n hn hnN t ht y
  exact hL0bound N ν hN hRange fIn W E γ C₀' hC₀' hD n hn hnN t ht y

/-- The same bias estimate with a chosen positive defect scale: `∃ C > 0, ∃ C₀' > 0`
before the remaining quantifiers.  Taking `C₀' = 1` suffices. -/
theorem trkF2_bias_bound_refData_defectChoice
    (T C0 m κ : ℝ) (hT : 0 < T) (hm : 3 < m) (hκ : 0 < κ)
    (φ : Pos → ℝ) (hφ : trkF1_Mollifier φ) (M0 : ℝ) (hM0 : 0 < M0) :
    ∃ C : ℝ, 0 < C ∧ ∃ C₀' : ℝ, 0 < C₀' ∧
      ∀ (b : ℝ), 0 < b → ∃ L0 : ℝ, 0 < L0 ∧
        ∀ (N : ℕ) (ν : ℝ), 2 ≤ N → InRange L0 ν N →
          ∀ (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos)) (E : ℝ → Pos → Pos)
            (γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase),
            trkP3_RefData T C0 m κ ν C₀' N fIn W E γ →
            ∀ (n : ℕ), (N : ℝ) - (N : ℝ) ^ (1 / 3 : ℝ) ≤ (n : ℝ) →
              (n : ℝ) ≤ (N : ℝ) →
              ∀ t ∈ Icc (0 : ℝ) T, ∀ y : Pos,
                ‖((n : ℝ) / (N : ℝ)) •
                    trkF2_KaRho φ (trkF1_a N) fIn W γ t y - E t y‖ ≤
                  C * trkF1_a N := by
  obtain ⟨Cbase, hCbase, hbound⟩ := trkF2_bias_bound_refData T C0 m κ hT hm hκ φ hφ M0 hM0
  refine ⟨Cbase + 1, by linarith, 1, one_pos, ?_⟩
  intro b hb
  obtain ⟨L0, hL0, hL0b⟩ := hbound b hb
  refine ⟨L0, hL0, ?_⟩
  intro N ν hN hRange fIn W E γ hD n hn hnN t ht y
  exact hL0b N ν hN hRange fIn W E γ 1 one_pos hD n hn hnN t ht y
end VPFPChaos.Tracking.F2
