module

public import VPFPChaos.Tracking.F2.Bias
public import VPFPChaos.Tracking.F2.FlowContinuity
public import VPFPChaos.Tracking.RefData
public import VPFPChaos.Tracking.S2.All
public import VPFPChaos.Tracking.S3.WeakLimit
public import VPFPChaos.Tracking.S1.PosExistence

/-!
# Block F2 support: `RefData` spatial density domination and defect bias bound

The production files `F2/Flow.lean` and `F2/Bias.lean` still take `IsData`; the repaired
interface `trkF2All` takes `trkP3_RefData`.  This file proves, directly from
`trkP3_RefData`:

* `trkF2_rho_dominated_uniform`: the reference spatial law is dominated by a multiple
  of volume, with a single constant chosen only from `T, C₀, m, κ`;
* `trkF2_bias_bound_RefData_defect`: the bias bound with the exact constant
  `(C + C₀') * a`, where `C` is independent of the defect parameter `C₀'`.

The additive `C₀'` is unavoidable from the defect bound `‖K * ρ_t - E_t‖ ≤ C₀' N^{-1/3}`
when `C₀'` is quantified after the choice of constants; see the final remark.
-/

@[expose] public section

namespace VPFPChaos.Tracking.F2

open VPFPChaos
open VPFPChaos.Tracking
open VPFPChaos.Tracking.Interface
open VPFPChaos.Tracking.S2
open VPFPChaos.Tracking.S3
open VPFPChaos.Tracking.S1
open CoulombCutoff MeasureTheory Set Metric Filter Topology
open scoped NNReal ENNReal

/-- Irreducible wrapper for the first coordinate of the canonical S2 endpoint at
time `t` started at time `0`. -/
@[irreducible] noncomputable def trkF2_rhoRefPos {T C0 ν : ℝ} {E : ℝ → Pos → Pos}
    (hE : trkS2_FieldData T C0 E) (hT : 0 ≤ T) (hν0 : 0 ≤ ν)
    (w : C(ℝ≥0, Pos)) (z : Phase) (t : ℝ) : Pos :=
  (trkS2_refFlow hE hT hν0 w 0 z t).1

/-- Unfolding lemma for `trkF2_rhoRefPos`. -/
lemma trkF2_rhoRefPos_eq {T C0 ν : ℝ} {E : ℝ → Pos → Pos}
    (hE : trkS2_FieldData T C0 E) (hT : 0 ≤ T) (hν0 : 0 ≤ ν)
    (w : C(ℝ≥0, Pos)) (z : Phase) (t : ℝ) :
    trkF2_rhoRefPos hE hT hν0 w z t = (trkS2_refFlow hE hT hν0 w 0 z t).1 := by
  unfold trkF2_rhoRefPos
  rfl

/-- A `trkP3_RefData` datum gives the Carathéodory field data of block S2. -/
lemma trkF2_fieldData_of_RefData' {T C0 m κ ν C₀' : ℝ} {N : ℕ}
    {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hD : trkP3_RefData T C0 m κ ν C₀' N fIn W E γ) :
    trkS2_FieldData T C0 E where
  bounded := hD.field_le
  lip := hD.field_lip
  cont t _ := (trkP3_RefData_field_contDiff_x hD t).continuous
  meas x := by
    have hline : Measurable (fun t : ℝ => (t, x)) :=
      measurable_id.prodMk measurable_const
    exact hD.E_smooth.continuous.measurable.comp hline

set_option maxHeartbeats 800000 in
/-- **Spatial density domination for `RefData`, uniformly in all data.**  The constant
depends only on `T, C₀, m, κ`. -/
theorem trkF2_rho_dominated_uniform (T C0 m κ : ℝ)
    (hT : 0 < T) (hm : 3 < m) (hκ : 0 < κ) :
    ∃ M : ℝ, 0 < M ∧
      ∀ (ν C₀' : ℝ) (N : ℕ) (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos))
        (E : ℝ → Pos → Pos) (γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase),
        ∀ (_hν0 : 0 ≤ ν) (_hν1 : ν ≤ 1),
          trkP3_RefData T C0 m κ ν C₀' N fIn W E γ →
          ∀ t ∈ Icc (0 : ℝ) T,
            trkF2_rho fIn W γ t ≤ ENNReal.ofReal M • (volume : Measure Pos) := by
  classical
  obtain ⟨M, hMpos, hM⟩ := trkS2_all.2.2 T C0 m κ hT hm hκ
  refine ⟨M, hMpos, ?_⟩
  intro ν C₀' N fIn W E γ hν0 hν1 hD t ht
  have hField : trkS2_FieldData T C0 E := trkF2_fieldData_of_RefData' hD
  haveI hInitProb : IsProbabilityMeasure (initialMeasure fIn) :=
    trkS1_isProbabilityMeasure_initialMeasure fIn hD.mass
  haveI hWProb : IsProbabilityMeasure W := hD.wiener.isProbabilityMeasure
  haveI hOneProb : IsProbabilityMeasure (oneLaw fIn W) := by
    unfold oneLaw
    infer_instance
  set Φ : C(ℝ≥0, Pos) → ℝ → ℝ → Phase → Phase := trkS2_flowMap hField hT.le hν0
    with hΦ_def
  set Xf : Phase × C(ℝ≥0, Pos) → Pos :=
    fun p => trkF2_rhoRefPos hField hT.le hν0 p.2 p.1 t with hXf_def
  have hcont := trkF2_refFlow_continuous_eval_from hField hT.le hν0 hν1
    (s := 0) ⟨le_refl 0, hT.le⟩ (t := t) ⟨ht.1, ht.2⟩
  have hcont1 : Continuous (fun q : C(ℝ≥0, Pos) × Phase =>
      trkF2_rhoRefPos hField hT.le hν0 q.1 q.2 t) := by
    have hraw : Continuous (fun q : C(ℝ≥0, Pos) × Phase =>
        (trkS2_refFlow hField hT.le hν0 q.1 0 q.2 t).1) :=
      continuous_fst.comp hcont
    simpa [trkF2_rhoRefPos] using hraw
  have hXmeas : Measurable Xf := by
    rw [hXf_def]
    have hswap : Measurable (fun p : Phase × C(ℝ≥0, Pos) => (p.2, p.1)) :=
      measurable_snd.prodMk measurable_fst
    exact hcont1.measurable.comp hswap
  have hzeroW : ∀ᵐ w ∂W, noiseAt w 0 = 0 := by
    filter_upwards [wiener_ae_zero hD.wiener] with w hw
    simpa [noiseAt] using hw
  have hzero : ∀ᵐ p ∂(oneLaw fIn W), noiseAt p.2 0 = 0 :=
    (Measure.quasiMeasurePreserving_snd (μ := initialMeasure fIn) (ν := W)).ae hzeroW
  have hae : (fun p => (γ p t).1) =ᵐ[oneLaw fIn W] Xf := by
    filter_upwards [hD.solves, hzero] with p hRef hz
    have h0 := trkS3_isRef_to_refFrom hT.le hRef hz
    rcases h0 with ⟨hcont0, hint0, hstart0, hpos0, hvel0⟩
    have hγ0t : trkS2IsRefFrom ν E 0 t p.1 p.2 (γ p) := by
      refine ⟨hcont0.mono ?_, ?_, hstart0, ?_, ?_⟩
      · intro r hr; exact ⟨hr.1, hr.2.trans ht.2⟩
      · have hsub : uIcc (0 : ℝ) t ⊆ uIcc (0 : ℝ) T := by
          rw [uIcc_of_le ht.1, uIcc_of_le hT.le]
          exact Icc_subset_Icc le_rfl ht.2
        exact hint0.mono_set hsub
      · intro r hr; exact hpos0 r ⟨hr.1, hr.2.trans ht.2⟩
      · intro r hr; exact hvel0 r ⟨hr.1, hr.2.trans ht.2⟩
    let y := trkS2_refFlow hField hT.le hν0 p.2 0 p.1
    let γs : ℝ → Phase := fun u => ((y u).1, (y u).2 + trkS2_noise ν p.2 0 u)
    have hspec := trkS2_refFlow_spec hField hT.le hν0 p.2 (s := 0) ⟨le_refl 0, hT.le⟩ p.1
    have hy0 : y 0 = p.1 := hspec.2.1
    have hγs : trkS2IsRefFrom ν E 0 t p.1 p.2 γs := by
      have h := trkS2_isRefFrom_of_fieldSol (T := T) (ν := ν) (s := 0) (t := t)
        (E := E) (p := p.2) (y := y) hspec.1 (le_refl 0) ⟨ht.1, ht.2⟩
      rw [hy0] at h
      exact h
    have hFB := (trkS2_refFieldBound hField hT.le hν0 p.2 0 ⟨le_refl 0, hT.le⟩).2
    have heq := trkS2_refFrom_unique hFB hT.le (le_refl 0) ht.1 ht.2 hγ0t hγs
    have hAt : γ p t = γs t := heq t ⟨ht.1, le_rfl⟩
    rw [hXf_def]
    change (γ p t).1 = trkF2_rhoRefPos hField hT.le hν0 p.2 p.1 t
    rw [trkF2_rhoRefPos_eq]
    simpa [γs, y] using congrArg Prod.fst hAt
  have hρeq : trkF2_rho fIn W γ t = (oneLaw fIn W).map Xf := by
    unfold trkF2_rho
    exact Measure.map_congr hae
  rw [hρeq, Measure.le_iff]
  intro A hA
  rw [smul_apply, smul_eq_mul]
  have hXpre : MeasurableSet (Xf ⁻¹' A) := hXmeas hA
  rw [Measure.map_apply hXmeas hA]
  unfold oneLaw
  rw [Measure.prod_apply_symm (s := Xf ⁻¹' A) hXpre]
  have hfIn_bound : ∀ z : Phase, fIn z ≤ C0 * trkS2_weight m κ z := by
    intro z
    simpa [trkS2_weight, mul_assoc] using hD.bound z
  have hEcd : ∀ r ∈ Icc (0 : ℝ) T,
      ContDiff ℝ 1 (fun x : Pos => E r x) := fun r _ =>
    (trkP3_RefData_field_contDiff_x hD r).of_le (by simp)
  have hEmeas : ∀ x : Pos, Measurable (fun r : ℝ => E r x) := by
    intro x
    exact hD.E_smooth.continuous.measurable.comp (measurable_id.prodMk measurable_const)
  calc ∫⁻ w : C(ℝ≥0, Pos), (initialMeasure fIn) {z0 : Phase | Xf (z0, w) ∈ A} ∂W
      ≤ ∫⁻ _w : C(ℝ≥0, Pos), ENNReal.ofReal M * volume A ∂W := by
        refine lintegral_mono fun w => ?_
        change (initialMeasure fIn) {z0 : Phase | Xf (z0, w) ∈ A} ≤
          ENNReal.ofReal M * volume A
        let Ψ : Phase → Pos := fun z0 => trkF2_rhoRefPos hField hT.le hν0 w z0 t
        have hΨmeas : Measurable Ψ :=
          hcont1.measurable.comp (measurable_const.prodMk measurable_id)
        have hΦ_eq : (fun z0 : Phase => (Φ w 0 t z0).1) = Ψ := by
          funext z0
          rw [hΦ_def]
          dsimp only [Ψ]
          rw [trkF2_rhoRefPos_eq]
          unfold trkS2_flowMap
          rw [dif_pos ⟨⟨le_refl 0, hT.le⟩, ⟨ht.1, ht.2⟩⟩]
        have hsection : (initialMeasure fIn) {z0 : Phase | Xf (z0, w) ∈ A} =
            trkS2_spatialImage Φ w 0 t fIn A := by
          rw [hXf_def]
          change (initialMeasure fIn) {z0 : Phase |
              trkF2_rhoRefPos hField hT.le hν0 w z0 t ∈ A} =
            trkS2_spatialImage Φ w 0 t fIn A
          unfold trkS2_spatialImage initialMeasure
          rw [hΦ_eq, Measure.map_apply hΨmeas hA]
          rfl
        rw [hsection]
        have hdens := hM ν hν0 hν1 E hD.field_le hD.field_lip hEcd hEmeas
          fIn hD.measurable hD.nonneg hfIn_bound Φ (trkS2_flowMap_flowEq hField hT.le hν0)
          w 0 t (le_refl 0) ht.1 ht.2
        exact (Measure.le_iff.mp (trkS3_measure_le_of_densityMass hMpos.le hdens)) A hA
    _ = ENNReal.ofReal M * volume A := by
        rw [lintegral_const]
        simp

/-- `N^{-1/3} ≤ a` for `N ≥ 2`. -/
lemma trkF2_N_rpow13_le_a (N : ℕ) (hN : 2 ≤ N) :
    (N : ℝ) ^ (-(1 / 3 : ℝ)) ≤ trkF1_a N := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hL2 : (1 : ℝ) ≤ (trkF1_L N) ^ 2 := one_le_pow₀ (trkF2_L_ge_one N)
  have hbase : (1 : ℝ) / (N : ℝ) ≤ (trkF1_L N) ^ 2 / (N : ℝ) :=
    div_le_div_of_nonneg_right hL2 hNpos.le
  have hstep : ((N : ℝ)⁻¹) ^ (1 / 3 : ℝ) ≤ trkF1_a N := by
    unfold trkF1_a
    exact Real.rpow_le_rpow (by positivity) (by simpa [one_div] using hbase) (by norm_num)
  have hinv : ((N : ℝ)⁻¹) ^ (1 / 3 : ℝ) = (N : ℝ) ^ (-(1 / 3 : ℝ)) := by
    rw [Real.inv_rpow hNpos.le, Real.rpow_neg hNpos.le]
  rw [← hinv]
  exact hstep

set_option maxHeartbeats 800000 in
/-- **Defect-based bias bound under `RefData`.**  With `C` chosen only from
`T, C₀, m, κ, φ, M₀`, the bias is bounded by `(C + C₀') * a`.  The additive `C₀'`
is the exact dependence on the defect constant `C₀'` of `trkP3_RefData`. -/
theorem trkF2_bias_bound_RefData_defect :
    ∀ (T C0 m κ : ℝ), 0 < T → 3 < m → 0 < κ →
      ∀ (φ : Pos → ℝ), trkF1_Mollifier φ → ∀ (M0 : ℝ), 0 < M0 →
        ∃ C : ℝ, 0 < C ∧
        ∀ (b : ℝ), 0 < b → ∃ L0 : ℝ, 0 < L0 ∧
        ∀ (N : ℕ) (ν : ℝ), 2 ≤ N → InRange L0 ν N →
          ∀ (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos)) (E : ℝ → Pos → Pos)
            (γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase),
            ∀ (C₀' : ℝ), 0 < C₀' →
              trkP3_RefData T C0 m κ ν C₀' N fIn W E γ →
            ∀ (n : ℕ), (N : ℝ) - (N : ℝ) ^ (1 / 3 : ℝ) ≤ (n : ℝ) →
              (n : ℝ) ≤ (N : ℝ) →
              ∀ t ∈ Icc (0 : ℝ) T, ∀ y : Pos,
                ‖((n : ℝ) / (N : ℝ)) • trkF2_KaRho φ (trkF1_a N) fIn W γ t y - E t y‖ ≤
                  (C + C₀') * trkF1_a N := by
  intro T C0 m κ hT hm hκ φ hφ M0 _hM0
  have hφA : trkA1_Mollifier φ := trkF2_A1_mollifier hφ
  obtain ⟨M, hMpos, hMdom⟩ := trkF2_rho_dominated_uniform T C0 m κ hT hm hκ
  refine ⟨4 * Real.pi * M + max C0 0 + 1, by positivity, ?_⟩
  intro b _hb
  refine ⟨1, one_pos, ?_⟩
  intro N ν hN hRange fIn W E γ C₀' hC₀' hD n hn hnN t ht y
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hν0 : 0 ≤ ν := by
    have hpos : 0 < (N : ℝ) ^ (-(2 / 3 : ℝ)) *
        Real.exp (1 * Real.log (Real.exp 1 + (N : ℝ)) ^ (1 / 3 : ℝ)) := by positivity
    exact le_trans hpos.le hRange.1
  have hν1 : ν ≤ 1 := hRange.2
  let ρ : Measure Pos := trkF2_rho fIn W γ t
  have hInitProb : IsProbabilityMeasure (initialMeasure fIn) :=
    trkS1_isProbabilityMeasure_initialMeasure fIn hD.mass
  have hWProb : IsProbabilityMeasure W := hD.wiener.isProbabilityMeasure
  haveI : IsProbabilityMeasure ρ := by
    unfold ρ trkF2_rho oneLaw
    infer_instance
  have hρdom : ρ ≤ ENNReal.ofReal M • (volume : Measure Pos) := by
    simpa [ρ] using hMdom ν C₀' N fIn W E γ hν0 hν1 hD t ht
  have ha : 0 < trkF1_a N := trkF2_a_pos N hN
  have hAint : Integrable (fun x : Pos => trkA1_A φ (trkF1_a N) (y - x)) ρ :=
    trkF2_integrable_A hφA ha hMpos hρdom y
  have hkCint : Integrable (fun x : Pos => kC (y - x)) ρ :=
    trkF2_integrable_kC hMpos hρdom y
  have hAbound : ‖∫ x, trkA1_A φ (trkF1_a N) (y - x) ∂ρ‖ ≤
      4 * Real.pi * M * trkF1_a N :=
    trkF2_integral_A_bound hφA ha hMpos hρdom y
  have hKa_eq : trkF2_KaRho φ (trkF1_a N) fIn W γ t y =
      ∫ x, kC (y - x) ∂ρ - ∫ x, trkA1_A φ (trkF1_a N) (y - x) ∂ρ := by
    unfold trkF2_KaRho
    have hpt : ∀ x : Pos, trkF1_Ka φ (trkF1_a N) (y - x) =
        kC (y - x) - trkA1_A φ (trkF1_a N) (y - x) := by
      intro x
      rw [trkF2_Ka_eq_A1]
      unfold trkA1_A
      abel
    calc (∫ x, trkF1_Ka φ (trkF1_a N) (y - x) ∂ρ)
        = ∫ x, (kC (y - x) - trkA1_A φ (trkF1_a N) (y - x)) ∂ρ :=
          integral_congr_ae (Filter.Eventually.of_forall hpt)
      _ = ∫ x, kC (y - x) ∂ρ - ∫ x, trkA1_A φ (trkF1_a N) (y - x) ∂ρ :=
          integral_sub hkCint hAint
  have hdefect : ‖trkP3_conv ρ y - E t y‖ ≤ C₀' * (N : ℝ) ^ (-(1 / 3 : ℝ)) := by
    simpa [ρ, trkP3_conv, trkP3_rho, trkF2_rho] using hD.defect t ht y
  have hKE : ‖trkF2_KaRho φ (trkF1_a N) fIn W γ t y - E t y‖ ≤
      (4 * Real.pi * M + C₀') * trkF1_a N := by
    have hdiff : trkF2_KaRho φ (trkF1_a N) fIn W γ t y - E t y =
        (∫ x, kC (y - x) ∂ρ - E t y) -
          ∫ x, trkA1_A φ (trkF1_a N) (y - x) ∂ρ := by
      rw [hKa_eq]
      abel
    calc ‖trkF2_KaRho φ (trkF1_a N) fIn W γ t y - E t y‖
        = ‖(trkP3_conv ρ y - E t y) -
            ∫ x, trkA1_A φ (trkF1_a N) (y - x) ∂ρ‖ := by
          rw [hdiff]
          rfl
      _ ≤ ‖trkP3_conv ρ y - E t y‖ +
            ‖∫ x, trkA1_A φ (trkF1_a N) (y - x) ∂ρ‖ := norm_sub_le _ _
      _ ≤ C₀' * (N : ℝ) ^ (-(1 / 3 : ℝ)) + 4 * Real.pi * M * trkF1_a N :=
          add_le_add hdefect hAbound
      _ ≤ (4 * Real.pi * M + C₀') * trkF1_a N := by
          have hN13 := trkF2_N_rpow13_le_a N hN
          have h1 : C₀' * (N : ℝ) ^ (-(1 / 3 : ℝ)) ≤ C₀' * trkF1_a N :=
            mul_le_mul_of_nonneg_left hN13 hC₀'.le
          nlinarith [h1]
  let c : ℝ := (n : ℝ) / (N : ℝ)
  have hNrpow_le : (N : ℝ) ^ (1 / 3 : ℝ) ≤ (N : ℝ) := by
    have h := Real.rpow_le_rpow_of_exponent_le
      (x := (N : ℝ)) (by exact_mod_cast (by omega : 1 ≤ N)) (by norm_num : (1 / 3 : ℝ) ≤ 1)
    simpa [Real.rpow_one] using h
  have hn0 : 0 ≤ (n : ℝ) := by
    have : (0 : ℝ) ≤ (N : ℝ) - (N : ℝ) ^ (1 / 3 : ℝ) := by linarith
    exact le_trans this hn
  have hc0 : 0 ≤ c := div_nonneg hn0 hNpos.le
  have hc1 : c ≤ 1 := by
    rw [show c = (n : ℝ) / (N : ℝ) from rfl, div_le_one hNpos]
    exact hnN
  have hc_abs : |c| ≤ 1 := by rw [abs_of_nonneg hc0]; exact hc1
  have hcsub_abs : |c - 1| ≤ trkF1_a N := by
    have hle : c - 1 ≤ 0 := by linarith
    rw [abs_of_nonpos hle]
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
    have hpow_eq : (N : ℝ) ^ (1 / 3 : ℝ) / (N : ℝ) = (N : ℝ) ^ (-(2 / 3 : ℝ)) := by
      rw [div_eq_mul_inv]
      have hinv : (N : ℝ)⁻¹ = (N : ℝ) ^ (-(1 : ℝ)) := by
        rw [Real.rpow_neg hNpos.le, Real.rpow_one]
      rw [hinv, ← Real.rpow_add hNpos (1 / 3 : ℝ) (-(1 : ℝ))]
      congr 1
      norm_num
    rw [hpow_eq]
    exact trkF2_N_rpow_le_a N hN
  have hE_norm : ‖E t y‖ ≤ max C0 0 := (hD.field_le t ht y).trans (le_max_left _ _)
  have hsplit : c • trkF2_KaRho φ (trkF1_a N) fIn W γ t y - E t y =
      c • (trkF2_KaRho φ (trkF1_a N) fIn W γ t y - E t y) + (c - 1) • E t y := by
    rw [smul_sub, sub_smul, one_smul]
    abel
  rw [hsplit]
  calc ‖c • (trkF2_KaRho φ (trkF1_a N) fIn W γ t y - E t y) + (c - 1) • E t y‖
      ≤ ‖c • (trkF2_KaRho φ (trkF1_a N) fIn W γ t y - E t y)‖ +
          ‖(c - 1) • E t y‖ := norm_add_le _ _
    _ = |c| * ‖trkF2_KaRho φ (trkF1_a N) fIn W γ t y - E t y‖ +
          |c - 1| * ‖E t y‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ 1 * ((4 * Real.pi * M + C₀') * trkF1_a N) +
          trkF1_a N * max C0 0 := by
        refine add_le_add ?_ ?_
        · exact mul_le_mul hc_abs hKE (norm_nonneg _) zero_le_one
        · exact mul_le_mul hcsub_abs hE_norm (norm_nonneg _) ha.le
    _ ≤ ((4 * Real.pi * M + max C0 0 + 1) + C₀') * trkF1_a N := by
        nlinarith [ha]

end VPFPChaos.Tracking.F2
