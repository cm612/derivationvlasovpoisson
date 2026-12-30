module

public import RieszChaos.ProofsB.S5.ForceDeriv.S5ForceDerivUniform

public import RieszChaos.ProofsB.S5.ForceDeriv.S5ForceDerivBounds01

/-!
# Pointwise all-order derivative bounds for the scaled force `Q_l`

This file converts the uniform weighted bound `WBu_predictionQ_uniform` into
the scaled derivative estimate of `PredictionScaledForceDerivInput`, first in
the transition region, then in the inner and outer regions, and finally for
every phase point.
-/

@[expose] public section

open RieszChaos MeasureTheory Set Filter Topology
open scoped Real BigOperators ContDiff InnerProductSpace

namespace RieszChaos
open RieszChaos MeasureTheory Set Filter Topology
open scoped Real BigOperators ContDiff InnerProductSpace
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma predictionRadius_rpow_neg_le_M_transition
    (row : ScalesRow) (hrow : IsSignScaleRow row) (hd : (row.d : ℝ) < 1)
    {α : ℝ} (_hα : IsRieszExponent α) (hdα : (row.d : ℝ) ≤ 2 - α)
    {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hl : 0 < lval) (hlh : lval ≤ signH row N)
    {Y W : Pos} (hY2B : ‖Y‖ ≤ 2 * predictionRadius row N lval W)
    (k : ℕ) (hk : 1 ≤ k) :
    (predictionRadius row N lval W) ^ (-α - (k : ℝ)) ≤
      3 ^ (3 - (row.d : ℝ)) * predictionM row N lval Y W *
        lval ^ (-((k - 1 : ℕ) : ℝ)) := by
  set B : ℝ := predictionRadius row N lval W with hBdef
  set d : ℝ := (row.d : ℝ) with hddef
  have hB0 : 0 < B := predictionRadius_pos row hN hl W
  have hB1 : B ≤ 1 := by
    have h1 := predictionRadius_le_signH (row := row) hd hN hl hlh W
    have h2 := signH_le_one'' row hrow hN
    linarith
  have hBl : lval ≤ B := predictionRadius_ge_lval row hd hN hl hlh W
  have hbase : 0 < B + ‖Y‖ := add_pos_of_pos_of_nonneg hB0 (norm_nonneg Y)
  have hsum : B + ‖Y‖ ≤ 3 * B := by linarith
  have hexpneg : -(3 - d) ≤ 0 := by
    have := hd; linarith
  have hpow3 : (3 * B) ^ (-(3 - d)) ≤ (B + ‖Y‖) ^ (-(3 - d)) :=
    Real.rpow_le_rpow_of_nonpos hbase hsum hexpneg
  have hM : (B + ‖Y‖) ^ (-(3 - d)) ≤ predictionM row N lval Y W := by
    unfold predictionM
    have h1 : (B + ‖Y‖) ^ (-(3 - d)) = (B + ‖Y‖) ^ (-3 + d) := by congr 1; ring
    rw [h1]
    have hnn : 0 ≤ (B + ‖Y‖) ^ (-3 + d) := Real.rpow_nonneg hbase.le _
    linarith
  have h3pow : (3 * B) ^ (-(3 - d)) = 3 ^ (-(3 - d)) * B ^ (-(3 - d)) :=
    Real.mul_rpow (by norm_num) hB0.le
  have h3eq : (3 : ℝ) ^ (3 - d) * 3 ^ (-(3 - d)) = 1 := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
    have : (3 - d) + -(3 - d) = 0 := by ring
    rw [this, Real.rpow_zero]
  have h3nn : 0 ≤ (3 : ℝ) ^ (3 - d) := Real.rpow_nonneg (by norm_num) _
  have hB3 : B ^ (-(3 - d)) ≤ 3 ^ (3 - d) * predictionM row N lval Y W := by
    have h3m : (3 : ℝ) ^ (3 - d) * (3 * B) ^ (-(3 - d)) = B ^ (-(3 - d)) := by
      rw [h3pow]
      calc (3 : ℝ) ^ (3 - d) * (3 ^ (-(3 - d)) * B ^ (-(3 - d)))
          = ((3 : ℝ) ^ (3 - d) * 3 ^ (-(3 - d))) * B ^ (-(3 - d)) := by ring
        _ = B ^ (-(3 - d)) := by rw [h3eq, one_mul]
    calc B ^ (-(3 - d)) = (3 : ℝ) ^ (3 - d) * (3 * B) ^ (-(3 - d)) := h3m.symm
      _ ≤ (3 : ℝ) ^ (3 - d) * (B + ‖Y‖) ^ (-(3 - d)) :=
          mul_le_mul_of_nonneg_left hpow3 h3nn
      _ ≤ (3 : ℝ) ^ (3 - d) * predictionM row N lval Y W :=
          mul_le_mul_of_nonneg_left hM h3nn
  have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    exact_mod_cast (by omega : (k - 1 : ℕ) = k - 1)
  have hsplit : B ^ (-α - (k : ℝ)) =
      B ^ (2 - d - α) * B ^ (-(3 - d)) * B ^ (-((k - 1 : ℕ) : ℝ)) := by
    calc B ^ (-α - (k : ℝ))
        = B ^ ((2 - d - α) + (-(3 - d)) + (-((k - 1 : ℕ) : ℝ))) := by
            congr 1
            rw [hcast]; ring
      _ = B ^ (2 - d - α) * B ^ (-(3 - d)) * B ^ (-((k - 1 : ℕ) : ℝ)) := by
            rw [Real.rpow_add hB0, Real.rpow_add hB0]
  have hBfirst : B ^ (2 - d - α) ≤ 1 :=
    Real.rpow_le_one hB0.le hB1 (by linarith)
  have hBlast : B ^ (-((k - 1 : ℕ) : ℝ)) ≤ lval ^ (-((k - 1 : ℕ) : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hl hBl
      (by
        have hk0 : (0 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast Nat.zero_le (k - 1)
        linarith)
  have hB3nn : 0 ≤ B ^ (-(3 - d)) := Real.rpow_nonneg hB0.le _
  have hM1 : 1 ≤ predictionM row N lval Y W :=
    predictionM_ge_one row hN hl Y W
  calc B ^ (-α - (k : ℝ))
      = B ^ (2 - d - α) * B ^ (-(3 - d)) * B ^ (-((k - 1 : ℕ) : ℝ)) := hsplit
    _ ≤ 1 * (3 ^ (3 - d) * predictionM row N lval Y W) *
          lval ^ (-((k - 1 : ℕ) : ℝ)) := by
        refine mul_le_mul (mul_le_mul hBfirst hB3 hB3nn (by norm_num)) hBlast ?_ ?_
        · exact Real.rpow_nonneg hB0.le _
        · exact mul_nonneg zero_le_one (mul_nonneg
            (Real.rpow_nonneg (by norm_num) _) (by linarith))
    _ = 3 ^ (3 - (row.d : ℝ)) * predictionM row N lval Y W *
          lval ^ (-((k - 1 : ℕ) : ℝ)) := by ring

lemma rpow_neg_le_M_outer
    (row : ScalesRow) (hrow : IsSignScaleRow row) (hd : (row.d : ℝ) < 1)
    {α : ℝ} (hα : IsRieszExponent α) (hdα : (row.d : ℝ) ≤ 2 - α)
    {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hl : 0 < lval) (hlh : lval ≤ signH row N)
    {Y W : Pos} (hY : 2 * predictionRadius row N lval W ≤ ‖Y‖)
    (k : ℕ) (hk : 1 ≤ k) :
    ‖Y‖ ^ (-α - (k : ℝ)) ≤
      max 1 ((3 / 2 : ℝ) ^ (3 - (row.d : ℝ))) *
        predictionM row N lval Y W * lval ^ (-((k - 1 : ℕ) : ℝ)) := by
  set d : ℝ := (row.d : ℝ) with hddef
  have hBpos : 0 < predictionRadius row N lval W := predictionRadius_pos row hN hl W
  have hBle : predictionRadius row N lval W ≤ ‖Y‖ := by linarith
  have hBl : lval ≤ ‖Y‖ := le_trans (predictionRadius_ge_lval row hd hN hl hlh W) hBle
  have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    exact_mod_cast (by omega : (k - 1 : ℕ) = k - 1)
  have hM1 : 1 ≤ predictionM row N lval Y W :=
    predictionM_ge_one row hN hl Y W
  have hMnn : 0 ≤ predictionM row N lval Y W := by linarith
  have hlpow : 0 ≤ lval ^ (-((k - 1 : ℕ) : ℝ)) := Real.rpow_nonneg hl.le _
  have hmaxnn : 0 ≤ max 1 ((3 / 2 : ℝ) ^ (3 - d)) := by positivity
  have hbase : 0 < max 1 ((3 / 2 : ℝ) ^ (3 - d)) := by positivity
  have hYnn : 0 ≤ ‖Y‖ := norm_nonneg Y
  have hYpos : 0 < ‖Y‖ := by
    have : 0 < 2 * predictionRadius row N lval W := by positivity
    linarith
  rcases le_or_gt ‖Y‖ 1 with hYle | hYgt
  · -- small `|Y|`
    have hbasepos : 0 < predictionRadius row N lval W + ‖Y‖ := by positivity
    have hsum_le : predictionRadius row N lval W + ‖Y‖ ≤ (3 / 2 : ℝ) * ‖Y‖ := by
      have : predictionRadius row N lval W ≤ ‖Y‖ / 2 := by linarith
      linarith
    have hexpneg : -(3 - d) ≤ 0 := by
      have := hd; linarith
    have hpow33 : ((3 / 2 : ℝ) * ‖Y‖) ^ (-(3 - d)) ≤
        (predictionRadius row N lval W + ‖Y‖) ^ (-(3 - d)) :=
      Real.rpow_le_rpow_of_nonpos hbasepos hsum_le hexpneg
    have hM : (predictionRadius row N lval W + ‖Y‖) ^ (-(3 - d)) ≤
        predictionM row N lval Y W := by
      unfold predictionM
      have h1 : (predictionRadius row N lval W + ‖Y‖) ^ (-(3 - d)) =
          (predictionRadius row N lval W + ‖Y‖) ^ (-3 + d) := by congr 1; ring
      rw [h1]
      have hnn : 0 ≤ (predictionRadius row N lval W + ‖Y‖) ^ (-3 + d) :=
        Real.rpow_nonneg hbasepos.le _
      linarith
    have h32 : ((3 / 2 : ℝ) * ‖Y‖) ^ (-(3 - d)) =
        (3 / 2 : ℝ) ^ (-(3 - d)) * ‖Y‖ ^ (-(3 - d)) :=
      Real.mul_rpow (by norm_num) hYnn
    have hY33 : ‖Y‖ ^ (-(3 - d)) ≤ (max 1 ((3 / 2 : ℝ) ^ (3 - d))) *
        predictionM row N lval Y W := by
      have h32eq : (3 / 2 : ℝ) ^ (-(3 - d)) =
          ((3 / 2 : ℝ) ^ (3 - d))⁻¹ := by
        rw [← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3 / 2)]
      have hle1 : (3 / 2 : ℝ) ^ (-(3 - d)) ≤ 3 / 2 := by
        -- 3/2 > 1 and exponent negative, so the power is < 1 < 3/2
        have h := Real.rpow_le_one_of_one_le_of_nonpos
          (by norm_num : (1 : ℝ) ≤ 3 / 2) hexpneg
        linarith
      calc ‖Y‖ ^ (-(3 - d))
          = (3 / 2 : ℝ) ^ (3 - d) * ((3 / 2 : ℝ) * ‖Y‖) ^ (-(3 - d)) := by
              rw [h32]
              have h3eq : (3 / 2 : ℝ) ^ (3 - d) * (3 / 2 : ℝ) ^ (-(3 - d)) = 1 := by
                rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 3 / 2)]
                have : (3 - d) + -(3 - d) = 0 := by ring
                rw [this, Real.rpow_zero]
              calc ‖Y‖ ^ (-(3 - d))
                  = 1 * ‖Y‖ ^ (-(3 - d)) := by rw [one_mul]
                _ = ((3 / 2 : ℝ) ^ (3 - d) * (3 / 2 : ℝ) ^ (-(3 - d))) *
                      ‖Y‖ ^ (-(3 - d)) := by rw [h3eq]
                _ = (3 / 2 : ℝ) ^ (3 - d) *
                      ((3 / 2 : ℝ) ^ (-(3 - d)) * ‖Y‖ ^ (-(3 - d))) := by ring
        _ ≤ (3 / 2 : ℝ) ^ (3 - d) * (predictionRadius row N lval W + ‖Y‖) ^ (-(3 - d)) := by
            have h32nn : 0 ≤ (3 / 2 : ℝ) ^ (3 - d) := Real.rpow_nonneg (by norm_num) _
            exact mul_le_mul_of_nonneg_left hpow33 h32nn
        _ ≤ max 1 ((3 / 2 : ℝ) ^ (3 - d)) * predictionM row N lval Y W := by
            exact mul_le_mul (le_max_right (1 : ℝ) ((3 / 2 : ℝ) ^ (3 - d))) hM
              (Real.rpow_nonneg hbasepos.le _) hmaxnn
    have hpow_split : ‖Y‖ ^ (-α - (k : ℝ)) =
        ‖Y‖ ^ (-(3 - d)) * ‖Y‖ ^ (-(α + (k : ℝ) - (3 - d))) := by
      rw [← Real.rpow_add hYpos]
      congr 1
      ring
    have hsmall_exp : ‖Y‖ ^ (-(α + (k : ℝ) - (3 - d))) ≤ ‖Y‖ ^ (-((k - 1 : ℕ) : ℝ)) := by
      have hle : -(α + (k : ℝ) - (3 - d)) ≥ -((k - 1 : ℕ) : ℝ) := by
        rw [hcast]
        have : α + (k : ℝ) - (3 - d) ≤ (k : ℝ) - 1 := by
          have := hdα
          have hd' : d = (row.d : ℝ) := rfl
          linarith
        linarith
      exact Real.rpow_le_rpow_of_exponent_ge hYpos hYle hle
    have hYkm : ‖Y‖ ^ (-((k - 1 : ℕ) : ℝ)) ≤ lval ^ (-((k - 1 : ℕ) : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hl hBl
        (by
          have hk0 : (0 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast Nat.zero_le (k - 1)
          linarith)
    calc ‖Y‖ ^ (-α - (k : ℝ))
        = ‖Y‖ ^ (-(3 - d)) * ‖Y‖ ^ (-(α + (k : ℝ) - (3 - d))) := hpow_split
      _ ≤ ‖Y‖ ^ (-(3 - d)) * ‖Y‖ ^ (-((k - 1 : ℕ) : ℝ)) := by
          exact mul_le_mul_of_nonneg_left hsmall_exp (Real.rpow_nonneg hYpos.le _)
      _ ≤ ((max 1 ((3 / 2 : ℝ) ^ (3 - d))) * predictionM row N lval Y W) *
            lval ^ (-((k - 1 : ℕ) : ℝ)) := by
          exact mul_le_mul hY33 hYkm (Real.rpow_nonneg hYpos.le _)
            (mul_nonneg hmaxnn hMnn)
      _ = max 1 ((3 / 2 : ℝ) ^ (3 - d)) * predictionM row N lval Y W *
            lval ^ (-((k - 1 : ℕ) : ℝ)) := by ring
  · -- `|Y| > 1`
    have hYle1 : ‖Y‖ ^ (-α - (k : ℝ)) ≤ 1 := by
      have h1 : (1 : ℝ) ≤ ‖Y‖ := le_of_lt hYgt
      have hexp : -α - (k : ℝ) ≤ 0 := by
        have := hα.pos; have hk0 : (0 : ℝ) ≤ (k : ℝ) := by positivity
        linarith
      exact Real.rpow_le_one_of_one_le_of_nonpos h1 hexp
    have hlp : 1 ≤ lval ^ (-((k - 1 : ℕ) : ℝ)) := by
      refine Real.one_le_rpow_of_pos_of_le_one_of_nonpos hl ?_ ?_
      · have h2 := signH_le_one'' row hrow hN
        linarith
      · have : (0 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by positivity
        linarith
    calc ‖Y‖ ^ (-α - (k : ℝ)) ≤ 1 := hYle1
      _ ≤ max 1 ((3 / 2 : ℝ) ^ (3 - d)) := le_max_left _ _
      _ ≤ max 1 ((3 / 2 : ℝ) ^ (3 - d)) * predictionM row N lval Y W := by
          have := le_mul_of_one_le_right hmaxnn hM1
          linarith
      _ ≤ max 1 ((3 / 2 : ℝ) ^ (3 - d)) * predictionM row N lval Y W *
            lval ^ (-((k - 1 : ℕ) : ℝ)) := by
          exact le_mul_of_one_le_right (mul_nonneg hmaxnn hMnn) hlp

end RieszChaos

namespace RieszChaos
open RieszChaos MeasureTheory Set Filter Topology
open scoped Real BigOperators ContDiff InnerProductSpace
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]


lemma eventuallyEq_iteratedFDeriv_eq_of_nhds {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f g : Phase → F} {p : Phase} {k : ℕ}
    (h : f =ᶠ[𝓝 p] g) :
    iteratedFDeriv ℝ k f p = iteratedFDeriv ℝ k g p := by
  exact (h.iteratedFDeriv ℝ k).eq_of_nhds

lemma norm_iteratedFDeriv_scaledPredictionQ_outer
    {α : ℝ} (hα : IsRieszExponent α) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    (row : ScalesRow) {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hl : 0 < lval)
    (k : ℕ) (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : Phase),
      let b := signBPrime row N
      let h := signH row N
      let Y := b • p.1
      let W := (b / h) • p.2
      let B := predictionRadius row N lval W
      2 * B < ‖Y‖ →
      ‖iteratedFDeriv ℝ k
          (fun q : Phase => scaledPredictionQ α χ row N lval b h q) p‖ ≤
        C * h * b ^ (k - 1) * ‖Y‖ ^ (-α - (k : ℝ)) := by
  set b : ℝ := signBPrime row N with hbdef
  set h : ℝ := signH row N with hhdef
  have hbpos : 0 < b := signBPrime_pos' row hN
  have hhpos : 0 < h := signH_pos'' row hN
  have hbne : b ≠ 0 := hbpos.ne'
  obtain ⟨Ck, hCk0, hCk⟩ := iteratedFDeriv_scaledKernel_fst_le hα.pos b hbpos k
  refine ⟨Ck, hCk0, ?_⟩
  intro p
  dsimp only
  intro hOuter
  set Y : Pos := b • p.1 with hYdef
  set W : Pos := (b / h) • p.2 with hWdef
  set B : ℝ := predictionRadius row N lval W with hBdef
  have hB0 : 0 < B := predictionRadius_pos row hN hl W
  have hYne : Y ≠ 0 := by
    intro hY0
    have : ‖Y‖ = 0 := by rw [hY0, norm_zero]
    linarith
  have hp1 : p.1 ≠ 0 := by
    intro hp0
    apply hYne
    simp [hYdef, hp0]
  let Uset : Set Phase :=
    {q : Phase | 2 * predictionRadius row N lval ((b / h) • q.2) < ‖b • q.1‖}
  have hUopen : IsOpen Uset := by
    have hlin1 : Continuous (fun q : Phase => b • q.1) :=
      ((b • ContinuousLinearMap.fst ℝ Pos Pos : Phase →L[ℝ] Pos).continuous)
    have hcont1 : Continuous (fun q : Phase => ‖b • q.1‖) :=
      continuous_norm.comp hlin1
    have hlin2 : Continuous (fun q : Phase => (b / h) • q.2) :=
      (((b / h) • ContinuousLinearMap.snd ℝ Pos Pos : Phase →L[ℝ] Pos).continuous)
    have hθpos : 0 < predictionTheta row N lval := predictionTheta_pos row hN hl
    have hcont2 : Continuous (fun q : Phase =>
        predictionRadius row N lval ((b / h) • q.2)) :=
      (contDiff_predictionRadius row N lval hθpos).continuous.comp hlin2
    exact isOpen_lt (continuous_const.mul hcont2) hcont1
  have hpU : p ∈ Uset := by
    simpa [Uset, hYdef, hWdef, hBdef] using hOuter
  have hEqKernel : (fun q : Phase => scaledPredictionQ α χ row N lval b h q)
      =ᶠ[𝓝 p] fun q : Phase => (h / b) • rieszKernel α (b • q.1) := by
    exact Filter.eventually_of_mem (hUopen.mem_nhds hpU)
      (fun q hq => scaledPredictionQ_eq_kernel_of_two_mul_lt hχ row hN hl q hq)
  have hEqDeriv := eventuallyEq_iteratedFDeriv_eq_of_nhds (k := k) hEqKernel
  rw [hEqDeriv]
  have hKinf : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun q : Phase => rieszKernel α (b • q.1)) p :=
    (contDiffAt_rieszKernel α hYne).comp p
      ((b • ContinuousLinearMap.fst ℝ Pos Pos : Phase →L[ℝ] Pos).contDiff.contDiffAt)
  have hKcd : ContDiffAt ℝ (k : WithTop ℕ∞)
      (fun q : Phase => rieszKernel α (b • q.1)) p :=
    hKinf.of_le (by exact_mod_cast le_top : (k : WithTop ℕ∞) ≤ (⊤ : ℕ∞))
  have hsmul := iteratedFDeriv_const_smul_apply' (𝕜 := ℝ) (f := fun q : Phase =>
    rieszKernel α (b • q.1)) (x := p) (i := k) (a := h / b) hKcd
  rw [hsmul, norm_smul]
  have hratio_abs : ‖h / b‖ = h / b :=
    Real.norm_of_nonneg (div_nonneg hhpos.le hbpos.le)
  rw [hratio_abs]
  have hKbound := hCk p.1 p.2 hp1
  have hKbound' : ‖iteratedFDeriv ℝ k (fun q : Phase => rieszKernel α (b • q.1)) p‖ ≤
      Ck * b ^ k * ‖Y‖ ^ (-α - (k : ℝ)) := by
    simpa [Y, hYdef] using hKbound
  calc (h / b) * ‖iteratedFDeriv ℝ k (fun q : Phase => rieszKernel α (b • q.1)) p‖
      ≤ (h / b) * (Ck * b ^ k * ‖Y‖ ^ (-α - (k : ℝ))) := by
        exact mul_le_mul_of_nonneg_left hKbound' (div_nonneg hhpos.le hbpos.le)
    _ = Ck * h * b ^ (k - 1) * ‖Y‖ ^ (-α - (k : ℝ)) := by
        have hbpow : b ^ k = b * b ^ (k - 1) := by
          conv_lhs => rw [show k = (k - 1) + 1 by omega]
          rw [pow_succ']
        field_simp [hbne]
        rw [hbpow]
        ring

end RieszChaos

namespace RieszChaos
open RieszChaos MeasureTheory Set Filter Topology
open scoped Real BigOperators ContDiff InnerProductSpace
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]


lemma div_pow_eq_mul_rpow_neg (a b : ℝ) (hb : 0 < b) (n : ℕ) :
    (a / b) ^ n = a ^ n * b ^ (-(n : ℝ)) := by
  rw [div_eq_mul_inv, mul_pow, inv_pow, Real.rpow_neg hb.le, Real.rpow_natCast]

lemma iteratedFDeriv_scaledPredictionQ_eq_zero_of_lt
    {α : ℝ} {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) (row : ScalesRow)
    {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hl : 0 < lval) (k : ℕ)
    {b h : ℝ} (p : Phase)
    (hp : ‖b • p.1‖ < predictionRadius row N lval ((b / h) • p.2)) :
    iteratedFDeriv ℝ k (fun q : Phase => scaledPredictionQ α χ row N lval b h q) p = 0 := by
  have hEv := eventuallyEq_zero_scaledPredictionQ (α := α) hχ row hN hl p hp
  rw [eventuallyEq_iteratedFDeriv_eq_of_nhds (k := k) hEv]
  simp

end RieszChaos

namespace RieszChaos
open RieszChaos MeasureTheory Set Filter Topology
open scoped Real BigOperators ContDiff InnerProductSpace
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]



end RieszChaos
