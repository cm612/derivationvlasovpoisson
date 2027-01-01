module

public import VPFPChaos.Tracking.A3.FieldMeasurable
public import VPFPChaos.Tracking.A3.MaximalStrong
public import VPFPChaos.Tracking.A3.Coupling
public import VPFPChaos.Tracking.A3.Oscillation
public import VPFPChaos.Tracking.Interface.A2

/-!
# A3 support: the mollified coupling bound with explicit constants

Combines the maximal `L^q` bound, block A2 at the fixed conjugate exponent `q = p/(p-1)`,
and the coupling/Hölder estimate to bound the pairing of `w_a` against two coupled
probability measures with bounded densities.
-/

@[expose] public section

noncomputable section

namespace VPFPChaos.Tracking.A3

open CoulombCutoff MeasureTheory Set Metric Filter
open scoped NNReal ENNReal Pointwise Topology

open VPFPChaos.Tracking.A2
open VPFPChaos.Tracking.Interface

/-- `trkA3_lp` and `trkA2_lp` are the same function. -/
lemma trkA3_lp_eq_trkA2_lp (r : ℝ) (F : Pos → Pos) :
    trkA3_lp r F = trkA2_lp r F := rfl

/-- Maximal-function + A2 bound for the gradient of `w_a`. -/
lemma trkA3_w_gradient_lp_bound
    {p q : ℝ} (hp : 1 < p) (hp_lt : p < 3 / 2) (hqeq : q = p / (p - 1))
    {φ : Pos → ℝ} (hφ : trkA2_Mollifier φ)
    {C_A2 : ℝ}
    (hCA2 : ∀ (a r : ℝ), 0 < a → 2 ≤ r → ∀ (Q : Pos → Pos), Measurable Q →
      trkA2_lp r (trkA2_DKQ φ a Q) ≤
        ENNReal.ofReal (C_A2 * r) * trkA2_lp r Q)
    {a : ℝ} (ha : 0 < a) {Q : Pos → Pos}
    (hQ : ContDiff ℝ (⊤ : ℕ∞) Q) (hQs : HasCompactSupport Q) :
    (∫⁻ z : Pos, (trkA3_M (fun z : Pos =>
        ENNReal.ofReal ‖fderiv ℝ (trkA2_w φ a Q) z‖) z) ^ q ∂(volume : Measure Pos)) ^
        (1 / q) ≤
      ENNReal.ofReal (((q * (2 ^ q * 125 / (q - 1))) ^ (1 / q)) * (C_A2 * q)) *
        trkA3_lp q Q := by
  have hqpos : 0 < q := by
    have hp1 : 0 < p - 1 := by linarith
    rw [hqeq]
    positivity
  have hq1 : 1 < q := by
    have hp1 : 0 < p - 1 := by linarith
    rw [hqeq, one_lt_div hp1]
    linarith
  have hq3 : 3 < q := by
    have hp1 : 0 < p - 1 := by linarith
    rw [hqeq, lt_div_iff₀ hp1]
    nlinarith
  have hq2 : 2 ≤ q := by linarith
  have hQ1 : ContDiff ℝ 1 Q := hQ.of_le (by simp)
  let g : Pos → ℝ≥0∞ := fun z => ENNReal.ofReal ‖fderiv ℝ (trkA2_w φ a Q) z‖
  have hwa_cd : ContDiff ℝ 1 (trkA2_w φ a Q) := trkA3_w_contDiff_one hφ ha hQ1 hQs
  have hfderiv_cont : Continuous (fun z : Pos => fderiv ℝ (trkA2_w φ a Q) z) :=
    hwa_cd.continuous_fderiv one_ne_zero
  have hg_meas : Measurable g :=
    ENNReal.measurable_ofReal.comp (hfderiv_cont.norm.measurable)
  have hmax := trkA3_M_Lp (f := g) hg_meas hq1
  -- identify the `L^q` norm of `g` with `trkA3_lp q (DK_a * Q)`
  have hg_lp : (∫⁻ z : Pos, g z ^ q ∂(volume : Measure Pos)) ^ (1 / q) =
      trkA3_lp q (trkA2_DKQ φ a Q) := by
    unfold trkA3_lp
    congr 1
    refine lintegral_congr fun z => ?_
    dsimp [g]
    rw [trkA3_w_fderiv_norm hφ ha hQ1 hQs z,
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hqpos.le]
  -- A2 at `r = q`
  have hDKmeas : Measurable (trkA2_DKQ φ a Q) :=
    (trkA2_DKQ_continuous hφ ha hQ1 hQs).measurable
  have hA2raw := hCA2 a q ha hq2 Q hQ1.continuous.measurable
  have hA2 : trkA3_lp q (trkA2_DKQ φ a Q) ≤
      ENNReal.ofReal (C_A2 * q) * trkA3_lp q Q := by
    simpa [trkA3_lp_eq_trkA2_lp] using hA2raw
  let Kmax : ℝ := (q * (2 ^ q * 125 / (q - 1))) ^ (1 / q)
  have hKmax_pos : 0 < Kmax := by
    dsimp [Kmax]
    have hbase : 0 < q * (2 ^ q * 125 / (q - 1)) := by
      have h2 : 0 < (2 : ℝ) ^ q := Real.rpow_pos_of_pos (by norm_num) q
      positivity
    exact Real.rpow_pos_of_pos hbase _
  calc (∫⁻ z : Pos, (trkA3_M g z) ^ q ∂(volume : Measure Pos)) ^ (1 / q)
      ≤ ENNReal.ofReal Kmax * (∫⁻ z : Pos, g z ^ q ∂(volume : Measure Pos)) ^ (1 / q) :=
        hmax
    _ = ENNReal.ofReal Kmax * trkA3_lp q (trkA2_DKQ φ a Q) := by
        rw [hg_lp]
    _ ≤ ENNReal.ofReal Kmax * (ENNReal.ofReal (C_A2 * q) * trkA3_lp q Q) := by
        exact mul_le_mul_of_nonneg_left hA2 bot_le
    _ = ENNReal.ofReal (Kmax * (C_A2 * q)) * trkA3_lp q Q := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hKmax_pos.le]


/-- Fixed-coupling bound for the potential `w_a`: coupling/Hölder plus the maximal and
A2 estimates for its gradient. -/
lemma trkA3_w_pairing_bound
    {p q : ℝ} (hp : 1 < p) (hp_lt : p < 3 / 2) (hqeq : q = p / (p - 1))
    {φ : Pos → ℝ} (hφ : trkA2_Mollifier φ)
    {C_A2 : ℝ}
    (hCA2 : ∀ (a r : ℝ), 0 < a → 2 ≤ r → ∀ (Q : Pos → Pos), Measurable Q →
      trkA2_lp r (trkA2_DKQ φ a Q) ≤
        ENNReal.ofReal (C_A2 * r) * trkA2_lp r Q)
    {M : ℝ} (hM : 0 < M)
    {η η' : Measure Pos} [IsProbabilityMeasure η] [IsProbabilityMeasure η']
    (hηdens : η ≤ ENNReal.ofReal M • (volume : Measure Pos))
    (hη'dens : η' ≤ ENNReal.ofReal M • (volume : Measure Pos))
    {π : Measure (Pos × Pos)} [IsProbabilityMeasure π]
    (hπfst : π.map Prod.fst = η) (hπsnd : π.map Prod.snd = η')
    {a : ℝ} (ha : 0 < a) {Q : Pos → Pos}
    (hQ : ContDiff ℝ (⊤ : ℕ∞) Q) (hQs : HasCompactSupport Q) :
    ENNReal.ofReal |(∫ y : Pos, trkA2_w φ a Q y ∂η) -
        (∫ y : Pos, trkA2_w φ a Q y ∂η')| ≤
      ENNReal.ofReal (2 * (1024 / 3) * (2 * M) ^ (1 / q)) *
        (∫⁻ q : Pos × Pos, ENNReal.ofReal (‖q.1 - q.2‖ ^ p) ∂π) ^ (1 / p) *
        (ENNReal.ofReal (((q * (2 ^ q * 125 / (q - 1))) ^ (1 / q)) * (C_A2 * q)) *
          trkA3_lp q Q) := by
  have hQ1 : ContDiff ℝ 1 Q := hQ.of_le (by simp)
  let wa : Pos → ℝ := fun y => trkA2_w φ a Q y
  have hwa_cd : ContDiff ℝ 1 wa := trkA3_w_contDiff_one hφ ha hQ1 hQs
  have hwa_meas : Measurable wa := hwa_cd.continuous.measurable
  obtain ⟨b, hb0, hbab⟩ := trkA3_w_bounded hφ ha hQ1 hQs
  let g : Pos → ℝ≥0∞ := fun z => ENNReal.ofReal ‖fderiv ℝ (trkA2_w φ a Q) z‖
  let G : Pos → ℝ≥0∞ := fun z => trkA3_M g z
  have hfderiv_cont : Continuous (fun z : Pos => fderiv ℝ (trkA2_w φ a Q) z) :=
    hwa_cd.continuous_fderiv one_ne_zero
  have hg_meas : Measurable g :=
    ENNReal.measurable_ofReal.comp (hfderiv_cont.norm.measurable)
  have hGmeas : Measurable G := trkA3_M_measurable hg_meas
  have hosc : ∀ x y : Pos, ENNReal.ofReal |wa x - wa y| ≤
      ENNReal.ofReal (1024 / 3) * ENNReal.ofReal ‖x - y‖ * (G x + G y) := by
    intro x y
    exact trkA3_oscillation hwa_cd x y
  have hcoup := trkA3_coupling_bound (π := π) (η := η) (η' := η') hπfst hπsnd
    (F := wa) hwa_meas hb0 hbab (G := G) hGmeas
    (p := p) (C := 1024 / 3) (M := M) hp (by positivity) hM hηdens hη'dens hosc
  rw [← hqeq] at hcoup
  have hgrad := trkA3_w_gradient_lp_bound (p := p) (q := q) hp hp_lt hqeq hφ hCA2 ha hQ hQs
  have hgradG : (∫⁻ z : Pos, G z ^ q ∂(volume : Measure Pos)) ^ (1 / q) ≤
      ENNReal.ofReal (((q * (2 ^ q * 125 / (q - 1))) ^ (1 / q)) * (C_A2 * q)) *
        trkA3_lp q Q := by
    simpa [G, g] using hgrad
  calc ENNReal.ofReal |(∫ y : Pos, trkA2_w φ a Q y ∂η) -
        (∫ y : Pos, trkA2_w φ a Q y ∂η')|
      ≤ ENNReal.ofReal (2 * (1024 / 3) * (2 * M) ^ (1 / q)) *
          (∫⁻ q : Pos × Pos, ENNReal.ofReal (‖q.1 - q.2‖ ^ p) ∂π) ^ (1 / p) *
          (∫⁻ z : Pos, G z ^ q ∂(volume : Measure Pos)) ^ (1 / q) := hcoup
    _ ≤ ENNReal.ofReal (2 * (1024 / 3) * (2 * M) ^ (1 / q)) *
          (∫⁻ q : Pos × Pos, ENNReal.ofReal (‖q.1 - q.2‖ ^ p) ∂π) ^ (1 / p) *
          (ENNReal.ofReal (((q * (2 ^ q * 125 / (q - 1))) ^ (1 / q)) * (C_A2 * q)) *
            trkA3_lp q Q) := by
        refine mul_le_mul_of_nonneg_left hgradG bot_le

end VPFPChaos.Tracking.A3
