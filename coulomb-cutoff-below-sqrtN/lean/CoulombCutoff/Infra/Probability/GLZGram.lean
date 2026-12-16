module

public import CoulombCutoff.Infra.Probability.GLZSteps

/-!
# The column moment in the Giné--Latała--Zinn bound (node A.I6.4)

Bound for the `L^q(μ^{⊗N})` norm of `Z_J(y) = ‖∑_{k∈J} H(·, y_k)‖_{L²(μ)}` (`colMoment`):
`‖Z_J‖_q ≤ C (√N ‖H‖₂ + √q √N ‖H‖_op + q ‖H‖_row)` (`glz_Z_moment`), the term that
[GLZ, Thm 3.2] obtain from Talagrand's inequality (their Prop. 3.1). Here instead (see
`harness/notes/A.I6.4.md`): `Z_J² = ∑_k g(y_k,y_k) + ∑_{j≠k} g(y_j,y_k)` with the Gram kernel
`g(y,y') = ∫ H(z,y) H(z,y') dμ(z)` (`kerGram`), which is centred, with
`‖g‖₂ ≤ ‖H‖_op ‖H‖₂`, `‖g‖_row ≤ ‖H‖_op ‖H‖_row`, `‖g‖_∞ ≤ ‖H‖_row²`; the diagonal by
`nonneg_sum_moment`; the off-diagonal by a random partition into decoupled rectangles, Step A at
exponent `q/2`, where `‖∑_{k∈J'} g(·,y_k)‖_{L²} ≤ ‖H‖_op Z_{J'}` feeds back the column moment
itself, and Step B; the resulting quadratic inequality is absorbed (`glz_absorb_arith`).
Main declarations: `kerGram`, `colMoment`, `glz_Z_moment`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory ProbabilityTheory
open scoped ENNReal

universe u

variable {α : Type*} [MeasurableSpace α]

/-- Gram kernel `g(y, y') = ∫ H(z, y) H(z, y') dμ(z)` of a kernel `H`. -/
noncomputable def kerGram (μ : Measure α) (H : α → α → ℝ) (y y' : α) : ℝ :=
  ∫ z, H z y * H z y' ∂μ

/-- Column moment `‖ y ↦ ‖∑_{k∈J} H(·, y_k)‖_{L²(μ)} ‖_{L^q(μ^{⊗N})}`. -/
noncomputable def colMoment (μ : Measure α) (H : α → α → ℝ) (N : ℕ) (J : Finset (Fin N))
    (q : ℝ) : ℝ≥0∞ :=
  (∫⁻ y : Fin N → α, eLpNorm (fun z => ∑ k ∈ J, H z (y k)) 2 μ ^ q
    ∂(Measure.pi fun _ : Fin N => μ)) ^ (1 / q)

/-- Operator-norm bound for a fixed finite-norm measurable `v`: `‖T_H v‖₂ ≤ ‖H‖_op ‖v‖₂`. -/
theorem eLpNorm_op_le (μ : Measure α) (H : α → α → ℝ) (v : α → ℝ) (hv : Measurable v)
    (hc : eLpNorm v 2 μ ≠ ⊤) :
    eLpNorm (fun z => ∫ z', H z z' * v z' ∂μ) 2 μ ≤ opNormL2 μ H * eLpNorm v 2 μ := by
  set c := eLpNorm v 2 μ with hcdef
  by_cases h0 : c = 0
  · have hv0 : v =ᵐ[μ] 0 := (eLpNorm_eq_zero_iff (by norm_num)).1 h0
    have : (fun z => ∫ z', H z z' * v z' ∂μ) = fun _ => 0 := by
      funext z
      rw [integral_congr_ae (g := fun _ => (0:ℝ)) (hv0.mono fun x hx => by simp [hx])]
      simp
    rw [this, h0]; simp
  · have hcr : 0 < c.toReal := ENNReal.toReal_pos h0 hc
    set r : ℝ := c.toReal⁻¹ with hr
    have hg : eLpNorm (r • v) 2 μ ≤ 1 := by
      rw [eLpNorm_const_smul, ← hcdef]
      have : ‖r‖ₑ = ENNReal.ofReal r := by rw [Real.eNorm_eq_ofReal (by positivity)]
      rw [this, hr, ← ENNReal.ofReal_toReal hc, ← ENNReal.ofReal_mul (by positivity)]
      rw [ENNReal.toReal_ofReal (by positivity)]
      simp [inv_mul_cancel₀ hcr.ne']
    have hle : eLpNorm (fun z => ∫ z', H z z' * (r • v) z' ∂μ) 2 μ ≤ opNormL2 μ H :=
      le_iSup₂_of_le (r • v) (hv.const_smul r) (le_iSup_of_le hg le_rfl)
    have heq : (fun z => ∫ z', H z z' * (r • v) z' ∂μ) =
        r • (fun z => ∫ z', H z z' * v z' ∂μ) := by
      funext z
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [← integral_const_mul]
      congr 1; funext z'; ring
    rw [heq, eLpNorm_const_smul] at hle
    have hr0 : ‖r‖ₑ ≠ 0 := by simp [hr, hcr.ne', hc]
    have hrt : ‖r‖ₑ ≠ ⊤ := by simp
    have hrc : ‖r‖ₑ * c = 1 := by
      have : ‖r‖ₑ = ENNReal.ofReal r := by rw [Real.eNorm_eq_ofReal (by positivity)]
      rw [this, hr, ← ENNReal.ofReal_toReal hc, ← ENNReal.ofReal_mul (by positivity)]
      rw [ENNReal.toReal_ofReal (by positivity)]
      simp [inv_mul_cancel₀ hcr.ne']
    calc _ = c * (‖r‖ₑ * eLpNorm (fun z => ∫ z', H z z' * v z' ∂μ) 2 μ) := by
          rw [← mul_assoc, mul_comm c, hrc, one_mul]
      _ ≤ c * opNormL2 μ H := mul_le_mul_right hle _
      _ = _ := mul_comm _ _
section Gram

variable (μ : Measure α) [IsProbabilityMeasure μ] (H : α → α → ℝ)

/-- G1: the Gram kernel is jointly measurable (`StronglyMeasurable.integral_prod_right'`). -/
theorem measurable_kerGram (hH : Measurable (Function.uncurry H)) :
    Measurable (Function.uncurry (kerGram μ H)) := by
  have hm : Measurable (fun p : (α × α) × α => H p.2 p.1.1 * H p.2 p.1.2) := by
    have h1 : Measurable (fun p : (α × α) × α => H p.2 p.1.1) :=
      hH.comp (measurable_snd.prodMk (measurable_fst.comp measurable_fst))
    have h2 : Measurable (fun p : (α × α) × α => H p.2 p.1.2) :=
      hH.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
    exact h1.mul h2
  exact (hm.stronglyMeasurable.integral_prod_right').measurable

omit [IsProbabilityMeasure μ] in
/-- G2: the Gram kernel is symmetric. -/
theorem kerGram_symm (y y' : α) : kerGram μ H y y' = kerGram μ H y' y := by
  simp only [kerGram, mul_comm]

/-- G3: `|g| ≤ B²` if `|H| ≤ B` (`μ` is a probability measure). -/
theorem abs_kerGram_le (hH : Measurable (Function.uncurry H)) (B : ℝ)
    (hB : ∀ z y, |H z y| ≤ B) (y y' : α) : |kerGram μ H y y'| ≤ B ^ 2 := by
  have h := norm_integral_le_of_norm_le_const (μ := μ) (f := fun z => H z y * H z y')
    (C := B ^ 2) (Filter.Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, abs_mul, sq]
      exact mul_le_mul (hB z y) (hB z y') (abs_nonneg _) ((abs_nonneg _).trans (hB z y)))
  simpa [kerGram] using h

/-- G4: the Gram kernel of a kernel centred in its second variable is centred
(Fubini: `∫ g(y,y') dμ(y') = ∫ H(z,y) (∫ H(z,y') dμ(y')) dμ(z) = 0`). -/
theorem integral_kerGram_eq_zero (hH : Measurable (Function.uncurry H)) (B : ℝ)
    (hB : ∀ z y, |H z y| ≤ B) (hc : ∀ z, ∫ z', H z z' ∂μ = 0) (y : α) :
    ∫ y', kerGram μ H y y' ∂μ = 0 := by
  have hint : Integrable (Function.uncurry fun (y' : α) (z : α) => H z y * H z y') (μ.prod μ) := by
    refine Integrable.of_bound (C := |B| * |B|) ?_ ?_
    · have h1 : Measurable (fun p : α × α => H p.2 y) := hH.comp (measurable_snd.prodMk measurable_const)
      have h2 : Measurable (fun p : α × α => H p.2 p.1) := hH.comp (measurable_snd.prodMk measurable_fst)
      exact (h2.mul h1).aestronglyMeasurable.congr (Filter.Eventually.of_forall fun p => by
        simp [Function.uncurry, mul_comm])
    · refine Filter.Eventually.of_forall fun p => ?_
      simp only [Function.uncurry, Real.norm_eq_abs, abs_mul]
      have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB p.2 y)
      rw [abs_of_nonneg hB0]
      exact mul_le_mul (hB p.2 y) (hB p.2 p.1) (abs_nonneg _) hB0
  have hswap := integral_integral_swap (μ := μ) (ν := μ) (f := fun (y' : α) (z : α) => H z y * H z y') hint
  simp only [kerGram]
  rw [hswap]
  simp [integral_const_mul, hc]

omit [IsProbabilityMeasure μ] in
/-- Measurability of `y ↦ ‖∑_{k∈J} H(·, y_k)‖_{L²(μ)}` (as an `ℝ≥0∞`-valued function). -/
theorem measurable_colMoment_inner [SFinite μ] (hH : Measurable (Function.uncurry H)) {N : ℕ}
    (J : Finset (Fin N)) :
    Measurable (fun y : Fin N → α => eLpNorm (fun z => ∑ k ∈ J, H z (y k)) 2 μ) := by
  have hF : Measurable (fun p : (Fin N → α) × α => ∑ k ∈ J, H p.2 (p.1 k)) := by
    refine Finset.measurable_sum _ fun k _ => ?_
    exact hH.comp (measurable_snd.prodMk ((measurable_pi_apply k).comp measurable_fst))
  have : (fun y : Fin N → α => eLpNorm (fun z => ∑ k ∈ J, H z (y k)) 2 μ) =
      fun y => (∫⁻ z, ‖∑ k ∈ J, H z (y k)‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) := by
    funext y
    have hm : Measurable (fun z => ∑ k ∈ J, H z (y k)) :=
      hF.comp (measurable_const.prodMk measurable_id)
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hm.aestronglyMeasurable]
    simp
  rw [this]
  exact (Measurable.lintegral_prod_right' (f := fun p : (Fin N → α) × α =>
    ‖∑ k ∈ J, H p.2 (p.1 k)‖ₑ ^ (2 : ℝ)) (hF.enorm.pow_const _)).pow_const _

/-- `∑_{k∈J} g(z, y_k) = ∫ H(z,w) v(w) dμ(w)` with `v = ∑_{k∈J} H(·, y_k)`. -/
theorem sum_kerGram_eq (hH : Measurable (Function.uncurry H))
    (hs : ∀ z z', H z z' = H z' z) (B : ℝ) (hB : ∀ z y, |H z y| ≤ B) {N : ℕ}
    (J : Finset (Fin N)) (y : Fin N → α) (z : α) :
    ∑ k ∈ J, kerGram μ H z (y k) = ∫ w, H z w * ∑ k ∈ J, H w (y k) ∂μ := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB z z)
  have hint : ∀ k, Integrable (fun w => H z w * H w (y k)) μ := fun k => by
    refine Integrable.of_bound (C := B * B) ?_ (Filter.Eventually.of_forall fun w => ?_)
    · exact ((hH.comp (measurable_const.prodMk measurable_id)).mul
        (hH.comp (measurable_id.prodMk measurable_const))).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hB z w) (hB w (y k)) (abs_nonneg _) hB0
  simp only [Finset.mul_sum]
  rw [integral_finsetSum _ fun k _ => hint k]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [kerGram]
  congr 1; funext w; rw [hs w z]

/-- G5 (D5): `∑_{k∈J} g(·, y_k) = H v` with `v = ∑_{k∈J} H(·, y_k)` (Fubini and symmetry),
hence `‖∑_{k∈J} g(·,y_k)‖_{L²} ≤ ‖H‖_op ‖v‖_{L²}` (homogeneity of `opNormL2`; if `‖v‖₂ = 0`
then `v = 0` a.e. and `H v = 0`). -/
theorem eLpNorm_sum_kerGram_le (hH : Measurable (Function.uncurry H))
    (hs : ∀ z z', H z z' = H z' z) (B : ℝ) (hB : ∀ z y, |H z y| ≤ B) {N : ℕ}
    (J : Finset (Fin N)) (y : Fin N → α) :
    eLpNorm (fun z => ∑ k ∈ J, kerGram μ H z (y k)) 2 μ ≤
      opNormL2 μ H * eLpNorm (fun z => ∑ k ∈ J, H z (y k)) 2 μ := by
  have hm : Measurable (fun z => ∑ k ∈ J, H z (y k)) :=
    Finset.measurable_sum _ fun k _ => hH.comp (measurable_id.prodMk measurable_const)
  have hfin : eLpNorm (fun z => ∑ k ∈ J, H z (y k)) 2 μ ≠ ⊤ := by
    refine (MemLp.of_bound hm.aestronglyMeasurable (J.card * B)
      (Filter.Eventually.of_forall fun z => ?_)).eLpNorm_ne_top
    calc ‖∑ k ∈ J, H z (y k)‖ ≤ ∑ k ∈ J, ‖H z (y k)‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ J, B := Finset.sum_le_sum fun k _ => hB z (y k)
      _ = _ := by simp
  rw [show (fun z => ∑ k ∈ J, kerGram μ H z (y k)) =
    fun z => ∫ w, H z w * (∑ k ∈ J, H w (y k)) ∂μ from
      funext fun z => sum_kerGram_eq μ H hH hs B hB J y z]
  exact eLpNorm_op_le μ H _ hm hfin

/-- G6: the column moment of `g` is at most `‖H‖_op` times that of `H` (from G5). -/
theorem colMoment_kerGram_le (hH : Measurable (Function.uncurry H))
    (hs : ∀ z z', H z z' = H z' z) (B : ℝ) (hB : ∀ z y, |H z y| ≤ B) {N : ℕ}
    (J : Finset (Fin N)) {p : ℝ} (hp : 0 < p) :
    colMoment μ (kerGram μ H) N J p ≤ opNormL2 μ H * colMoment μ H N J p := by
  unfold colMoment
  have hmeas := (measurable_colMoment_inner μ H hH J).pow_const p
  calc (∫⁻ y : Fin N → α, eLpNorm (fun z => ∑ k ∈ J, kerGram μ H z (y k)) 2 μ ^ p
          ∂(Measure.pi fun _ : Fin N => μ)) ^ (1 / p)
      ≤ (∫⁻ y : Fin N → α, (opNormL2 μ H * eLpNorm (fun z => ∑ k ∈ J, H z (y k)) 2 μ) ^ p
          ∂(Measure.pi fun _ : Fin N => μ)) ^ (1 / p) := by
        refine ENNReal.rpow_le_rpow (lintegral_mono fun y => ?_) (by positivity)
        exact ENNReal.rpow_le_rpow (eLpNorm_sum_kerGram_le μ H hH hs B hB J y) hp.le
    _ = opNormL2 μ H * (∫⁻ y : Fin N → α, eLpNorm (fun z => ∑ k ∈ J, H z (y k)) 2 μ ^ p
          ∂(Measure.pi fun _ : Fin N => μ)) ^ (1 / p) := by
        simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le]
        rw [lintegral_const_mul _ hmeas, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
          one_div, ENNReal.rpow_rpow_inv hp.ne']

omit [IsProbabilityMeasure μ] in
/-- The column moment is the `L^p` norm of `y ↦ ‖∑_{k∈J} H(·, y_k)‖_{L²}` in `ℝ≥0∞`. -/
theorem colMoment_eq_eLpNorm [SFinite μ] (hH : Measurable (Function.uncurry H)) {N : ℕ}
    (J : Finset (Fin N)) {p : ℝ} (hp : 0 < p) :
    colMoment μ H N J p = eLpNorm
      (fun y : Fin N → α => eLpNorm (fun z => ∑ k ∈ J, H z (y k)) 2 μ) (ENNReal.ofReal p)
      (Measure.pi fun _ : Fin N => μ) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hp) ENNReal.ofReal_ne_top
    (measurable_colMoment_inner μ H hH J).aestronglyMeasurable, ENNReal.toReal_ofReal hp.le]
  simp [colMoment]

/-- G7: the column moment is non-decreasing in the exponent (Lyapunov on a probability space,
`eLpNorm_le_eLpNorm_of_exponent_le`). -/
theorem colMoment_mono (hH : Measurable (Function.uncurry H)) (N : ℕ) (J : Finset (Fin N))
    {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) :
    colMoment μ H N J p ≤ colMoment μ H N J q := by
  rw [colMoment_eq_eLpNorm μ H hH J hp, colMoment_eq_eLpNorm μ H hH J (hp.trans_le hpq)]
  exact eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal hpq)

/-- G8: the column moments of a bounded kernel are finite (`Z_J ≤ N ‖H‖_∞`). -/
theorem iSup_colMoment_lt_top (hH : Measurable (Function.uncurry H)) (hsup : supNorm H < ⊤)
    (N : ℕ) {q : ℝ} (hq : 0 < q) :
    ⨆ J : Finset (Fin N), colMoment μ H N J q < ⊤ := by
  have hS : (N : ℝ≥0∞) * supNorm H < ⊤ := ENNReal.mul_lt_top (by simp) hsup
  have hbd : ∀ J : Finset (Fin N), colMoment μ H N J q ≤ (N : ℝ≥0∞) * supNorm H := by
    intro J
    rw [colMoment_eq_eLpNorm μ H hH J hq]
    have hin : ∀ y : Fin N → α, eLpNorm (fun z => ∑ k ∈ J, H z (y k)) 2 μ ≤
        (N : ℝ≥0∞) * supNorm H := by
      intro y
      have hm : Measurable (fun z => ∑ k ∈ J, H z (y k)) :=
        Finset.measurable_sum _ fun k _ => hH.comp (measurable_id.prodMk measurable_const)
      refine (eLpNorm_le_of_ae_eNorm_bound (C := (N : ℝ≥0∞) * supNorm H)
        hm.aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)).trans (by simp)
      calc ‖∑ k ∈ J, H z (y k)‖ₑ ≤ ∑ k ∈ J, ‖H z (y k)‖ₑ := enorm_sum_le _ _
        _ ≤ ∑ k ∈ J, supNorm H := Finset.sum_le_sum fun k _ =>
            le_iSup₂_of_le z (y k) le_rfl
        _ ≤ ∑ k : Fin N, supNorm H := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
        _ = (N : ℝ≥0∞) * supNorm H := by simp
    refine (eLpNorm_le_of_ae_eNorm_bound (C := (N : ℝ≥0∞) * supNorm H)
      (measurable_colMoment_inner μ H hH J).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => ?_)).trans (by simp)
    simpa using hin y
  exact lt_of_le_of_lt (iSup_le hbd) hS

/-- For a fixed second argument `y'`, `‖g(·,y')‖_{L²} ≤ ‖H‖_op ‖H(·,y')‖_{L²}`
(`g(·,y') = H h_{y'}` with `h_{y'} = H(·,y')`). -/
theorem eLpNorm_kerGram_le (hH : Measurable (Function.uncurry H))
    (hs : ∀ z z', H z z' = H z' z) (B : ℝ) (hB : ∀ z y, |H z y| ≤ B) (y' : α) :
    eLpNorm (fun y => kerGram μ H y y') 2 μ ≤ opNormL2 μ H * eLpNorm (fun w => H w y') 2 μ := by
  have hm : Measurable (fun w => H w y') := hH.comp (measurable_id.prodMk measurable_const)
  have hfin : eLpNorm (fun w => H w y') 2 μ ≠ ⊤ :=
    (MemLp.of_bound hm.aestronglyMeasurable B (Filter.Eventually.of_forall fun z => by
      simpa using hB z y')).eLpNorm_ne_top
  have : (fun y => kerGram μ H y y') = fun y => ∫ w, H y w * H w y' ∂μ := by
    funext y; simp only [kerGram]; congr 1; funext w; rw [hs w y]
  rw [this]
  exact eLpNorm_op_le μ H _ hm hfin

omit [IsProbabilityMeasure μ] in
/-- `‖f‖_{L²}² = ∫ ‖f‖ₑ²`. -/
theorem eLpNorm_two_sq {β : Type*} [MeasurableSpace β] (ν : Measure β) (f : β → ℝ)
    (hf : AEStronglyMeasurable f ν) : eLpNorm f 2 ν ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 ∂ν := by
  have := eLpNorm_nnreal_pow_eq_lintegral (p := 2) (by norm_num) hf
  simpa using this

/-- G9: `‖g‖₂ ≤ ‖H‖_op ‖H‖₂` (`g(·, y') = H h_{y'}` with `h_{y'} = H(·, y')`, then Tonelli). -/
theorem HNorm2_kerGram_le (hH : Measurable (Function.uncurry H))
    (hs : ∀ z z', H z z' = H z' z) (B : ℝ) (hB : ∀ z y, |H z y| ≤ B) :
    HNorm2 μ (kerGram μ H) ≤ opNormL2 μ H * HNorm2 μ H := by
  have hg := measurable_kerGram μ H hH
  have hHm : ∀ y', Measurable (fun w => H w y') := fun y' =>
    hH.comp (measurable_id.prodMk measurable_const)
  have hsq : HNorm2 μ (kerGram μ H) ^ 2 ≤ (opNormL2 μ H * HNorm2 μ H) ^ 2 := by
    have hg' : Measurable (fun p : α × α => kerGram μ H p.1 p.2) := hg
    have hH' : Measurable (fun p : α × α => H p.1 p.2) := hH
    have hE : Measurable (fun p : α × α => ‖H p.1 p.2‖ₑ ^ 2) := hH'.enorm.pow_const _
    unfold HNorm2
    rw [eLpNorm_two_sq _ _ hg'.aestronglyMeasurable, mul_pow,
      eLpNorm_two_sq _ _ hH'.aestronglyMeasurable]
    calc ∫⁻ p, ‖kerGram μ H p.1 p.2‖ₑ ^ 2 ∂μ.prod μ
        = ∫⁻ y', ∫⁻ y, ‖kerGram μ H y y'‖ₑ ^ 2 ∂μ ∂μ :=
          lintegral_prod_symm' _ (hg'.enorm.pow_const _)
      _ = ∫⁻ y', eLpNorm (fun y => kerGram μ H y y') 2 μ ^ 2 ∂μ := by
          refine lintegral_congr fun y' => ?_
          have hm : Measurable (fun y => kerGram μ H y y') :=
            hg.comp (measurable_id.prodMk measurable_const)
          exact (eLpNorm_two_sq μ _ hm.aestronglyMeasurable).symm
      _ ≤ ∫⁻ y', (opNormL2 μ H * eLpNorm (fun w => H w y') 2 μ) ^ 2 ∂μ :=
          lintegral_mono fun y' => pow_le_pow_left' (eLpNorm_kerGram_le μ H hH hs B hB y') 2
      _ = opNormL2 μ H ^ 2 * ∫⁻ y', eLpNorm (fun w => H w y') 2 μ ^ 2 ∂μ := by
          simp_rw [mul_pow]
          rw [lintegral_const_mul]
          have : (fun y' => eLpNorm (fun w => H w y') 2 μ ^ 2) =
              fun y' => ∫⁻ y, ‖H y y'‖ₑ ^ 2 ∂μ := funext fun y' => 
            eLpNorm_two_sq _ _ (hH.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
          rw [this]
          exact hE.lintegral_prod_left'
      _ = opNormL2 μ H ^ 2 * ∫⁻ p, ‖H p.1 p.2‖ₑ ^ 2 ∂μ.prod μ := by
          rw [lintegral_prod_symm' _ hE]
          congr 1
          refine lintegral_congr fun y' => ?_
          exact eLpNorm_two_sq _ _ (hH.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
  by_contra hc
  push Not at hc
  exact absurd hsq (not_le.2 (ENNReal.pow_lt_pow_left (by norm_num) hc))

/-- G10: `‖g‖_row ≤ ‖H‖_op ‖H‖_row` (`g(y, ·) = H h_y`, `‖h_y‖₂ = ‖H(y,·)‖₂` by symmetry). -/
theorem rowNorm_kerGram_le (hH : Measurable (Function.uncurry H))
    (hs : ∀ z z', H z z' = H z' z) (B : ℝ) (hB : ∀ z y, |H z y| ≤ B) :
    rowNorm μ (kerGram μ H) ≤ opNormL2 μ H * rowNorm μ H := by
  refine iSup_le fun y => ?_
  have h1 : (fun y' => kerGram μ H y y') = fun y' => kerGram μ H y' y :=
    funext fun y' => kerGram_symm μ H y y'
  have h2 : (fun w => H w y) = fun w => H y w := funext fun w => hs w y
  calc eLpNorm (fun y' => kerGram μ H y y') 2 μ
      = eLpNorm (fun y' => kerGram μ H y' y) 2 μ := by rw [h1]
    _ ≤ opNormL2 μ H * eLpNorm (fun w => H w y) 2 μ := eLpNorm_kerGram_le μ H hH hs B hB y
    _ ≤ opNormL2 μ H * rowNorm μ H := by
        rw [h2]
        exact mul_le_mul_right (le_iSup (fun z => eLpNorm (fun z' => H z z') 2 μ) y) _

/-- G11: `‖g‖_∞ ≤ ‖H‖_row²` (Cauchy--Schwarz and symmetry). -/
theorem supNorm_kerGram_le (hH : Measurable (Function.uncurry H))
    (hs : ∀ z z', H z z' = H z' z) (B : ℝ) (hB : ∀ z y, |H z y| ≤ B) :
    supNorm (kerGram μ H) ≤ rowNorm μ H ^ 2 := by
  have key : ∀ y y', ‖kerGram μ H y y'‖ₑ ≤ rowNorm μ H ^ 2 := by
    intro y y'
    have hcol : ∀ y, eLpNorm (fun z => H z y) 2 μ ≤ rowNorm μ H := fun y => by
      have : (fun z => H z y) = fun z => H y z := funext fun z => hs z y
      rw [this]
      exact le_iSup (fun z => eLpNorm (fun z' => H z z') 2 μ) y
    have hmeas : ∀ y, AEStronglyMeasurable (fun z => H z y) μ := fun y =>
      (hH.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
    calc ‖kerGram μ H y y'‖ₑ ≤ ∫⁻ z, ‖H z y * H z y'‖ₑ ∂μ := eNorm_integral_le_lintegral_eNorm _
      _ = eLpNorm ((fun z => H z y) • (fun z => H z y')) 1 μ := by
        rw [eLpNorm_one_eq_lintegral_eNorm ((hmeas y).smul (hmeas y'))]; rfl
      _ ≤ eLpNorm (fun z => H z y) 2 μ * eLpNorm (fun z => H z y') 2 μ :=
        eLpNorm_smul_le_mul_eLpNorm (p := 2) (q := 2) (r := 1) (hmeas y) (hmeas y')
      _ ≤ rowNorm μ H * rowNorm μ H := mul_le_mul' (hcol y) (hcol y')
      _ = rowNorm μ H ^ 2 := (sq _).symm
  exact iSup₂_le fun y y' => key y y'

/-- `Z_J(y)² = ∑_{k∈J} g(y_k,y_k) + ∑_{j≠k∈J} g(y_j,y_k)` (as `ENNReal.ofReal` of the real sum). -/
theorem sq_eLpNorm_sum_eq (hH : Measurable (Function.uncurry H)) (B : ℝ)
    (hB : ∀ z y, |H z y| ≤ B) {N : ℕ} (J : Finset (Fin N)) (y : Fin N → α) :
    eLpNorm (fun z => ∑ k ∈ J, H z (y k)) 2 μ ^ 2 =
      ENNReal.ofReal (∑ k ∈ J, kerGram μ H (y k) (y k) +
        ∑ j ∈ J, ∑ k ∈ J.erase j, kerGram μ H (y j) (y k)) := by
  have hB' : ∀ z y, |H z y| ≤ |B| := fun z y => (hB z y).trans (le_abs_self B)
  have hHm : ∀ k, Measurable (fun z => H z (y k)) := fun k =>
    hH.comp (measurable_id.prodMk measurable_const)
  have hint : ∀ j k, Integrable (fun z => H z (y j) * H z (y k)) μ := fun j k => by
    refine Integrable.of_bound (C := |B| * |B|) ((hHm j).mul (hHm k)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hB' z _) (hB' z _) (abs_nonneg _) ((abs_nonneg _).trans (hB' z (y j)))
  have hvm : Measurable (fun z => ∑ k ∈ J, H z (y k)) := Finset.measurable_sum _ fun k _ => hHm k
  have hsum : ∫ z, (∑ k ∈ J, H z (y k)) ^ 2 ∂μ = ∑ j ∈ J, ∑ k ∈ J, kerGram μ H (y j) (y k) := by
    simp_rw [sq, Finset.sum_mul_sum]
    rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => hint j k]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_finsetSum _ fun k _ => hint j k]
    rfl
  have hsplit : ∑ j ∈ J, ∑ k ∈ J, kerGram μ H (y j) (y k) =
      ∑ k ∈ J, kerGram μ H (y k) (y k) +
        ∑ j ∈ J, ∑ k ∈ J.erase j, kerGram μ H (y j) (y k) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [← Finset.add_sum_erase J _ hj]
  have hsqint : Integrable (fun z => (∑ k ∈ J, H z (y k)) ^ 2) μ := by
    simp_rw [sq, Finset.sum_mul_sum]
    exact integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => hint j k
  rw [← hsplit, ← hsum, ofReal_integral_eq_lintegral_ofReal hsqint
    (Filter.Eventually.of_forall fun z => sq_nonneg _),
    eLpNorm_two_sq μ _ hvm.aestronglyMeasurable]
  refine lintegral_congr fun z => ?_
  rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]

/-- D1: `Z_J² = ∑_{k∈J} g(y_k,y_k) + ∑_{j≠k∈J} g(y_j,y_k)` pointwise (expand the square under
`∫ dμ(z)`), hence `‖Z_J‖_q² ≤ ‖diag‖_{q/2} + ‖offdiag‖_{q/2}` (`eLpNorm_norm_rpow`, Minkowski
`eLpNorm_add_le` with `q/2 ≥ 1`). -/
theorem colMoment_sq_le (hH : Measurable (Function.uncurry H)) (B : ℝ)
    (hB : ∀ z y, |H z y| ≤ B) {q : ℝ} (hq : 2 ≤ q) {N : ℕ} (J : Finset (Fin N)) :
    colMoment μ H N J q ^ 2 ≤
      eLpNorm (fun y => ∑ k ∈ J, kerGram μ H (y k) (y k)) (ENNReal.ofReal (q / 2))
          (Measure.pi fun _ : Fin N => μ) +
        eLpNorm (fun y => ∑ j ∈ J, ∑ k ∈ J.erase j, kerGram μ H (y j) (y k))
          (ENNReal.ofReal (q / 2)) (Measure.pi fun _ : Fin N => μ) := by
  have hr : 1 ≤ q / 2 := by linarith
  have hr0 : 0 < q / 2 := by linarith
  have hq0 : 0 < q := by linarith
  set ν := Measure.pi fun _ : Fin N => μ with hν
  have hg := measurable_kerGram μ H hH
  have hgy : ∀ j k : Fin N, Measurable (fun y : Fin N → α => kerGram μ H (y j) (y k)) :=
    fun j k => by
      have := hg.comp ((measurable_pi_apply (δ := Fin N) (X := fun _ => α) j).prodMk
        (measurable_pi_apply k))
      exact this
  have hDm : Measurable (fun y : Fin N → α => ∑ k ∈ J, kerGram μ H (y k) (y k)) :=
    Finset.measurable_sum _ fun k _ => hgy k k
  have hOm : Measurable (fun y : Fin N → α =>
      ∑ j ∈ J, ∑ k ∈ J.erase j, kerGram μ H (y j) (y k)) :=
    Finset.measurable_sum _ fun j _ => Finset.measurable_sum _ fun k _ => hgy j k
  have hZm := measurable_colMoment_inner μ H hH J
  have hpt : ∀ y : Fin N → α, eLpNorm (fun z => ∑ k ∈ J, H z (y k)) 2 μ ^ 2 ≤
      ‖∑ k ∈ J, kerGram μ H (y k) (y k)‖ₑ +
        ‖∑ j ∈ J, ∑ k ∈ J.erase j, kerGram μ H (y j) (y k)‖ₑ := by
    intro y
    rw [sq_eLpNorm_sum_eq μ H hH B hB J y]
    refine ENNReal.ofReal_add_le.trans (add_le_add ?_ ?_)
    · exact Real.ofReal_le_enorm _
    · exact Real.ofReal_le_enorm _
  have hcol : colMoment μ H N J q ^ 2 =
      (∫⁻ y, (eLpNorm (fun z => ∑ k ∈ J, H z (y k)) 2 μ ^ 2) ^ (q / 2) ∂ν) ^ (1 / (q / 2)) := by
    unfold colMoment
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    have e1 : ∀ y : Fin N → α, (eLpNorm (fun z => ∑ k ∈ J, H z (y k)) 2 μ ^ 2) ^ (q / 2) =
        eLpNorm (fun z => ∑ k ∈ J, H z (y k)) 2 μ ^ q := fun y => by
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      congr 1; push_cast; ring
    simp_rw [e1]
    congr 1
    push_cast; field_simp
  rw [hcol]
  have hmink := ENNReal.lintegral_Lp_add_le (μ := ν)
    (f := fun y => ‖∑ k ∈ J, kerGram μ H (y k) (y k)‖ₑ)
    (g := fun y => ‖∑ j ∈ J, ∑ k ∈ J.erase j, kerGram μ H (y j) (y k)‖ₑ)
    hDm.enorm.aemeasurable hOm.enorm.aemeasurable hr
  have hconv : ∀ f : (Fin N → α) → ℝ, Measurable f →
      eLpNorm f (ENNReal.ofReal (q / 2)) ν = (∫⁻ y, ‖f y‖ₑ ^ (q / 2) ∂ν) ^ (1 / (q / 2)) := by
    intro f hf
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hr0) ENNReal.ofReal_ne_top
      hf.aestronglyMeasurable, ENNReal.toReal_ofReal hr0.le]
  rw [hconv _ hDm, hconv _ hOm]
  refine le_trans ?_ hmink
  refine ENNReal.rpow_le_rpow (lintegral_mono fun y => ?_) (by positivity)
  exact ENNReal.rpow_le_rpow (hpt y) hr0.le

end Gram

/-- A finite `supNorm` gives a real sup bound. -/
theorem abs_le_toReal_supNorm (H : α → α → ℝ) (hsup : supNorm H < ⊤) (z y : α) :
    |H z y| ≤ (supNorm H).toReal := by
  have h : ‖H z y‖ₑ ≤ supNorm H := le_iSup₂_of_le z y le_rfl
  have := ENNReal.toReal_mono hsup.ne h
  simpa using this

/-- `ofReal (g(y,y)) = ∫ ‖H(z,y)‖ₑ² dμ(z)`. -/
theorem ofReal_kerGram_diag (μ : Measure α) [IsProbabilityMeasure μ] (H : α → α → ℝ)
    (hH : Measurable (Function.uncurry H)) (B : ℝ) (hB : ∀ z y, |H z y| ≤ B) (y : α) :
    ENNReal.ofReal (kerGram μ H y y) = ∫⁻ z, ‖H z y‖ₑ ^ 2 ∂μ := by
  have hm : Measurable (fun z => H z y) := hH.comp (measurable_id.prodMk measurable_const)
  have hint : Integrable (fun z => H z y * H z y) μ :=
    Integrable.of_bound (C := |B| * |B|) (hm.mul hm).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_mul]
        have h0 : 0 ≤ B := (abs_nonneg _).trans (hB z y)
        rw [abs_of_nonneg h0]
        exact mul_le_mul (hB z y) (hB z y) (abs_nonneg _) h0)
  unfold kerGram
  rw [ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall fun z => mul_self_nonneg _)]
  refine lintegral_congr fun z => ?_
  rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs, sq]

/-- The diagonal `g(y,y) ≥ 0`. -/
theorem kerGram_diag_nonneg (μ : Measure α) (H : α → α → ℝ) (y : α) :
    0 ≤ kerGram μ H y y :=
  integral_nonneg fun z => mul_self_nonneg _

/-- `∫ ‖g(y,y)‖ₑ dμ = ‖H‖₂²`. -/
theorem lintegral_enorm_kerGram_diag (μ : Measure α) [IsProbabilityMeasure μ] (H : α → α → ℝ)
    (hH : Measurable (Function.uncurry H)) (B : ℝ) (hB : ∀ z y, |H z y| ≤ B) :
    ∫⁻ y, ‖kerGram μ H y y‖ₑ ∂μ = HNorm2 μ H ^ 2 := by
  have hH' : Measurable (fun p : α × α => H p.1 p.2) := hH
  have hE : Measurable (fun p : α × α => ‖H p.1 p.2‖ₑ ^ 2) := hH'.enorm.pow_const _
  unfold HNorm2
  rw [eLpNorm_two_sq _ _ hH'.aestronglyMeasurable, lintegral_prod_symm' _ hE]
  refine lintegral_congr fun y => ?_
  rw [← ofReal_kerGram_diag μ H hH B hB y, Real.enorm_eq_ofReal (kerGram_diag_nonneg μ H y)]

/-- `rowNorm ≤ supNorm` (probability measure). -/
theorem rowNorm_le_supNorm (μ : Measure α) [IsProbabilityMeasure μ] (H : α → α → ℝ)
    (hH : Measurable (Function.uncurry H)) : rowNorm μ H ≤ supNorm H := by
  refine iSup_le fun z => ?_
  have hm : Measurable (fun z' => H z z') := hH.comp (measurable_const.prodMk measurable_id)
  refine (eLpNorm_le_of_ae_eNorm_bound (C := supNorm H) hm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun z' => le_iSup₂_of_le z z' le_rfl)).trans (by simp)

/-- `g(y,y) ≤ ‖H‖_row²`. -/
theorem ofReal_kerGram_diag_le (μ : Measure α) [IsProbabilityMeasure μ] (H : α → α → ℝ)
    (hH : Measurable (Function.uncurry H)) (hs : ∀ z z', H z z' = H z' z)
    (B : ℝ) (hB : ∀ z y, |H z y| ≤ B) (y : α) :
    ENNReal.ofReal (kerGram μ H y y) ≤ rowNorm μ H ^ 2 := by
  rw [ofReal_kerGram_diag μ H hH B hB y]
  have hm : Measurable (fun z => H z y) := hH.comp (measurable_id.prodMk measurable_const)
  rw [← eLpNorm_two_sq μ _ hm.aestronglyMeasurable]
  have : (fun z => H z y) = fun z => H y z := funext fun z => hs z y
  rw [this]
  exact pow_le_pow_left' (le_iSup (fun z => eLpNorm (fun z' => H z z') 2 μ) y) 2

/-- D2: the diagonal `∑_{k∈J} g(y_k, y_k)`, `0 ≤ g(y,y) = ‖H(y,·)‖₂² ≤ ‖H‖_row²`,
`∫ g(y,y) dμ(y) = ‖H‖₂²`: by `nonneg_sum_moment` with `r = q/2` and
`Y_k = if k ∈ J then g(y_k, y_k) else 0`. -/
theorem glz_diag_moment :
    ∃ C : ℝ, 0 < C ∧ ∀ (α : Type u) [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
      (N : ℕ) (q : ℝ) (_ : 2 ≤ q) (H : α → α → ℝ)
      (_ : Measurable (Function.uncurry H)) (_ : ∀ z z', H z z' = H z' z)
      (_ : supNorm H < ⊤) (J : Finset (Fin N)),
      eLpNorm (fun y => ∑ k ∈ J, kerGram μ H (y k) (y k)) (ENNReal.ofReal (q / 2))
          (Measure.pi fun _ : Fin N => μ) ≤
        ENNReal.ofReal C * (ENNReal.ofReal N * HNorm2 μ H ^ 2 +
          ENNReal.ofReal q * rowNorm μ H ^ 2) := by
    classical
  obtain ⟨C0, hC0, hnn⟩ := nonneg_sum_moment.{u}
  refine ⟨C0, hC0, ?_⟩
  intro α _ μ _ N q hq H hH hs hsup J
  set ν := Measure.pi fun _ : Fin N => μ with hν
  set B := (supNorm H).toReal with hBdef
  have hB : ∀ z y, |H z y| ≤ B := abs_le_toReal_supNorm H hsup
  have hRt : rowNorm μ H < ⊤ := (rowNorm_le_supNorm μ H hH).trans_lt hsup
  set R := rowNorm μ H with hR
  set X : Fin N → α → ℝ := fun k x => if k ∈ J then kerGram μ H x x else 0 with hX
  have hgm : Measurable (fun x : α => kerGram μ H x x) :=
    (measurable_kerGram μ H hH).comp (measurable_id.prodMk measurable_id)
  have hXm : ∀ k, Measurable (X k) := fun k => by
    by_cases hk : k ∈ J
    · simpa [hX, hk] using hgm
    · simp [hX, hk]
  have hind : iIndepFun (fun k (y : Fin N → α) => X k (y k)) ν :=
    iIndepFun_pi (fun k => (hXm k).aemeasurable)
  have hb : (R ^ 2).toReal = (R ^ 2).toReal := rfl
  have hR2t : R ^ 2 < ⊤ := ENNReal.pow_lt_top hRt
  have hX0 : ∀ k x, 0 ≤ X k x := fun k x => by
    by_cases hk : k ∈ J
    · simpa [hX, hk] using kerGram_diag_nonneg μ H x
    · simp [hX, hk]
  have hXb : ∀ k x, X k x ≤ (R ^ 2).toReal := fun k x => by
    by_cases hk : k ∈ J
    · have := ofReal_kerGram_diag_le μ H hH hs B hB x
      simp only [hX, hk, if_true]
      exact (ENNReal.ofReal_le_iff_le_toReal hR2t.ne).1 this
    · simp only [hX, hk, if_false]; exact ENNReal.toReal_nonneg
  have hr : (1 : ℝ) ≤ q / 2 := by linarith
  have key := hnn (Fin N → α) ν N (fun k y => X k (y k))
    (fun k => (hXm k).comp (measurable_pi_apply k)) hind (R ^ 2).toReal
    (fun k y => hX0 k _) (fun k y => hXb k _) (q / 2) hr
  have hsum : (fun y : Fin N → α => ∑ k ∈ J, kerGram μ H (y k) (y k)) =
      fun y => ∑ k, X k (y k) := by
    funext y
    simp only [hX]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [hsum]
  refine key.trans (mul_le_mul' le_rfl ?_)
  have hE : ∀ k : Fin N, ∫⁻ y, ‖X k (y k)‖ₑ ∂ν ≤ HNorm2 μ H ^ 2 := fun k => by
    have hmp := (measurePreserving_eval (fun _ : Fin N => μ) k).lintegral_comp
      (f := fun x => ‖X k x‖ₑ) (hXm k).enorm
    have : ∫⁻ y, ‖X k (y k)‖ₑ ∂ν = ∫⁻ x, ‖X k x‖ₑ ∂μ := hmp
    rw [this, ← lintegral_enorm_kerGram_diag μ H hH B hB]
    refine lintegral_mono fun x => ?_
    by_cases hk : k ∈ J
    · simp [hX, hk]
    · simp [hX, hk]
  calc ∑ k, ∫⁻ y, ‖X k (y k)‖ₑ ∂ν + ENNReal.ofReal (q / 2 * (R ^ 2).toReal)
      ≤ ∑ _k : Fin N, HNorm2 μ H ^ 2 + ENNReal.ofReal q * R ^ 2 := by
        refine add_le_add (Finset.sum_le_sum fun k _ => hE k) ?_
        rw [ENNReal.ofReal_mul (by linarith), ENNReal.ofReal_toReal hR2t.ne]
        exact mul_le_mul' (ENNReal.ofReal_le_ofReal (by linarith)) le_rfl
    _ = _ := by simp

/-- Counting for the random partition: `#{I ⊆ J : j ∈ I, k ∉ I} = 2^{|J|-2}` for `j ≠ k` in `J`. -/
theorem card_powerset_filter_mem_not_mem {N : ℕ} (J : Finset (Fin N)) {j k : Fin N} (hj : j ∈ J)
    (hk : k ∈ J) (hjk : j ≠ k) :
    (J.powerset.filter fun I => j ∈ I ∧ k ∉ I).card = 2 ^ (J.card - 2) := by
  have hset : J.powerset.filter (fun I => j ∈ I ∧ k ∉ I) =
      ((J.erase j).erase k).powerset.image (insert j) := by
    ext I
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_image]
    constructor
    · rintro ⟨hIJ, hjI, hkI⟩
      refine ⟨I.erase j, ?_, Finset.insert_erase hjI⟩
      intro x hx
      simp only [Finset.mem_erase] at hx ⊢
      exact ⟨fun h => hkI (h ▸ hx.2), hx.1, hIJ hx.2⟩
    · rintro ⟨T, hT, rfl⟩
      have hjT : j ∉ T := fun h => by simpa using hT h
      refine ⟨?_, Finset.mem_insert_self _ _, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.1 hx with rfl | hx
        · exact hj
        · have := hT hx; simp only [Finset.mem_erase] at this; exact this.2.2
      · simp only [Finset.mem_insert, not_or]
        exact ⟨hjk.symm, fun h => by simpa using hT h⟩
  rw [hset, Finset.card_image_of_injOn, Finset.card_powerset, Finset.card_erase_of_mem,
    Finset.card_erase_of_mem hj]
  · congr 1
  · simp [Finset.mem_erase, hjk.symm, hk]
  · intro A hA B hB hAB
    have hjA : j ∉ A := fun h => by simpa using (Finset.mem_powerset.1 hA) h
    have hjB : j ∉ B := fun h => by simpa using (Finset.mem_powerset.1 hB) h
    have := congrArg (fun S => S.erase j) hAB
    simpa [Finset.erase_insert hjA, Finset.erase_insert hjB] using this

/-- D3a: random partition identity: each ordered pair `j ≠ k` of `J` has `j ∈ I`, `k ∉ I` for
exactly `2^{|J|-2}` subsets `I ⊆ J`. -/
theorem offdiag_eq_partition {β : Type*} (g : β → β → ℝ) {N : ℕ} (J : Finset (Fin N))
    (y : Fin N → β) :
    ∑ j ∈ J, ∑ k ∈ J.erase j, g (y j) (y k) =
      4 / 2 ^ J.card * ∑ I ∈ J.powerset, ∑ i ∈ I, ∑ k ∈ J \ I, g (y i) (y k) := by
  have inner : ∀ I ∈ J.powerset, ∑ i ∈ I, ∑ k ∈ J \ I, g (y i) (y k) =
      ∑ j ∈ J, ∑ k ∈ J, if j ∈ I ∧ k ∉ I then g (y j) (y k) else 0 := by
    intro I hI
    have hIJ := Finset.mem_powerset.1 hI
    rw [← Finset.sum_subset hIJ (f := fun j => ∑ k ∈ J, if j ∈ I ∧ k ∉ I then g (y j) (y k) else 0)]
    · refine Finset.sum_congr rfl fun i hi => ?_
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext k; simp [hi]
    · intro x _ hx; simp [hx]
  rw [Finset.sum_congr rfl inner, Finset.sum_comm]
  have swap : ∀ j ∈ J, ∑ I ∈ J.powerset, ∑ k ∈ J, (if j ∈ I ∧ k ∉ I then g (y j) (y k) else 0) =
      ∑ k ∈ J, ((J.powerset.filter fun I => j ∈ I ∧ k ∉ I).card : ℝ) * g (y j) (y k) := by
    intro j _
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [Finset.sum_congr rfl swap, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hsplit : ∑ k ∈ J, ((J.powerset.filter fun I => j ∈ I ∧ k ∉ I).card : ℝ) * g (y j) (y k) =
      ∑ k ∈ J.erase j, ((J.powerset.filter fun I => j ∈ I ∧ k ∉ I).card : ℝ) * g (y j) (y k) := by
    rw [← Finset.add_sum_erase J _ hj]
    have : (J.powerset.filter fun I => j ∈ I ∧ j ∉ I) = ∅ := by
      ext I; simp
    simp [this]
  have hc : ∀ k ∈ J.erase j, ((J.powerset.filter fun I => j ∈ I ∧ k ∉ I).card : ℝ) *
      g (y j) (y k) = (2 : ℝ) ^ (J.card - 2) * g (y j) (y k) := by
    intro k hk
    rw [card_powerset_filter_mem_not_mem J hj (Finset.mem_erase.1 hk).2
      (Finset.mem_erase.1 hk).1.symm]
    push_cast; rfl
  rw [hsplit, Finset.sum_congr rfl hc, ← Finset.mul_sum]
  by_cases hce : (J.erase j) = ∅
  · simp [hce]
  · obtain ⟨k, hk⟩ := Finset.nonempty_iff_ne_empty.2 hce
    have h2 : 2 ≤ J.card := by
      have := Finset.card_le_card (show ({j, k} : Finset (Fin N)) ⊆ J by
        intro x hx; simp at hx
        rcases hx with rfl | rfl
        · exact hj
        · exact (Finset.mem_erase.1 hk).2)
      rwa [Finset.card_pair (Finset.mem_erase.1 hk).1.symm] at this
    have h4 : (2 : ℝ) ^ J.card = 2 ^ (J.card - 2) * 4 := by
      rw [show J.card = (J.card - 2) + 2 by omega, pow_add]
      norm_num
    rw [h4]
    field_simp

/-- D3b: undecoupling by random partition: by D3a, `eLpNorm_const_smul`, the triangle
inequality `eLpNorm_sum_le` (`1 ≤ p`) and `Finset.exists_max_image` over `J.powerset`. -/
theorem eLpNorm_offdiag_le_partition {β : Type*} [MeasurableSpace β] {N : ℕ}
    (ν : Measure (Fin N → β)) (g : β → β → ℝ) (hg : Measurable (Function.uncurry g))
    (J : Finset (Fin N)) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    ∃ I ⊆ J, eLpNorm (fun y => ∑ j ∈ J, ∑ k ∈ J.erase j, g (y j) (y k)) p ν ≤
      4 * eLpNorm (fun y => ∑ i ∈ I, ∑ k ∈ J \ I, g (y i) (y k)) p ν := by
  set S : Finset (Fin N) → (Fin N → β) → ℝ := fun I y => ∑ i ∈ I, ∑ k ∈ J \ I, g (y i) (y k)
    with hS
  obtain ⟨I0, hI0, hmax⟩ := Finset.exists_max_image J.powerset (fun I => eLpNorm (S I) p ν)
    ⟨∅, Finset.empty_mem_powerset J⟩
  refine ⟨I0, Finset.mem_powerset.1 hI0, ?_⟩
  have hfun : (fun y => ∑ j ∈ J, ∑ k ∈ J.erase j, g (y j) (y k)) =
      (4 / 2 ^ J.card : ℝ) • ∑ I ∈ J.powerset, S I := by
    funext y
    simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, hS]
    exact offdiag_eq_partition g J y
  rw [hfun, eLpNorm_const_smul]
  calc ‖(4 / 2 ^ J.card : ℝ)‖ₑ * eLpNorm (∑ I ∈ J.powerset, S I) p ν
      ≤ ‖(4 / 2 ^ J.card : ℝ)‖ₑ * ∑ I ∈ J.powerset, eLpNorm (S I) p ν :=
        mul_le_mul_right (eLpNorm_sum_le hp) _
    _ ≤ ‖(4 / 2 ^ J.card : ℝ)‖ₑ * ∑ I ∈ J.powerset, eLpNorm (S I0) p ν :=
        mul_le_mul_right (Finset.sum_le_sum fun I hI => hmax I hI) _
    _ = 4 * eLpNorm (S I0) p ν := by
        rw [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul, ← mul_assoc]
        congr 1
        rw [Real.eNorm_eq_ofReal (by positivity)]
        have : ((2 ^ J.card : ℕ) : ℝ≥0∞) = ENNReal.ofReal (2 ^ J.card) := by
          rw [ENNReal.ofReal_pow (by norm_num)]; simp
        rw [this, ← ENNReal.ofReal_mul (by positivity)]
        rw [show (4 / 2 ^ J.card : ℝ) * 2 ^ J.card = 4 by field_simp]
        simp

/-- D4: decoupling of disjoint blocks: for disjoint `I, J`, `(y_I, y_J)` under `μ^{⊗N}` has the
law of `(x_I, w_J)` under `μ^{⊗N} ⊗ μ^{⊗N}` (the map `(x, w) ↦ (i ↦ if i ∈ I then x i else w i)`
is measure preserving: `measurePreserving_arrowProdEquivProdArrow`, `Measure.pi_map_pi`;
then `eLpNorm_comp_measurePreserving`). -/
theorem eLpNorm_disjoint_decouple (μ : Measure α) [IsProbabilityMeasure μ] (Ψ : α → α → ℝ)
    (hΨ : Measurable (Function.uncurry Ψ)) {N : ℕ} {I J : Finset (Fin N)} (hIJ : Disjoint I J)
    (p : ℝ≥0∞) :
    eLpNorm (fun y => ∑ i ∈ I, ∑ k ∈ J, Ψ (y i) (y k)) p (Measure.pi fun _ : Fin N => μ) =
      eLpNorm (fun xw : (Fin N → α) × (Fin N → α) => ∑ i ∈ I, ∑ k ∈ J, Ψ (xw.1 i) (xw.2 k)) p
        ((Measure.pi fun _ : Fin N => μ).prod (Measure.pi fun _ : Fin N => μ)) := by
    classical
  set ν := Measure.pi fun _ : Fin N => μ with hν
  have hmp : MeasurePreserving
      (fun xw : (Fin N → α) × (Fin N → α) => fun i : Fin N => if i ∈ I then xw.1 i else xw.2 i)
      (ν.prod ν) ν := by
    have h1 := (measurePreserving_arrowProdEquivProdArrow α α (Fin N) (fun _ => μ) (fun _ => μ)).symm
    have h2 := measurePreserving_pi (fun _ : Fin N => μ.prod μ) (fun _ : Fin N => μ)
      (f := fun i (p : α × α) => if i ∈ I then p.1 else p.2)
      (fun i => by
        by_cases hi : i ∈ I
        · simpa [hi] using measurePreserving_fst (μ := μ) (ν := μ)
        · simpa [hi] using measurePreserving_snd (μ := μ) (ν := μ))
    have := h2.comp h1
    convert this using 1
    funext xw i
    rfl
  have hmeas : Measurable (fun y : Fin N → α => ∑ i ∈ I, ∑ k ∈ J, Ψ (y i) (y k)) := by
    refine Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun k _ => ?_
    exact (hΨ.comp ((measurable_pi_apply i).prodMk (measurable_pi_apply k)) :
      Measurable (fun y : Fin N → α => Function.uncurry Ψ (y i, y k)))
  rw [← eLpNorm_comp_measurePreserving hmeas.aestronglyMeasurable hmp]
  congr 1
  funext xw
  simp only [Function.comp]
  refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun k hk => ?_
  have hki : k ∉ I := fun h => Finset.disjoint_left.1 hIJ h hk
  simp [hi, hki]

/-- Arithmetic of the step (pure `ℝ≥0∞` algebra): with `p = q/2 ≥ 2`, `glz_young_row` and
`glz_young_sup` at exponent `p`, `p ≤ q`, and `x y ≤ a²` for `x, y ≤ a`, where
`a = √N h + √q √N o + q R`. -/
theorem glz_Z_step_arith {q : ℝ} (hq : 4 ≤ q) (N : ℕ) {c2 cA cB : ℝ} (hc2 : 0 ≤ c2)
    (hcA : 0 ≤ cA) (hcB : 0 ≤ cB) (m Dg Og X Zg Φg Rg Hg M h o R : ℝ≥0∞)
    (hD1 : m ^ 2 ≤ Dg + Og)
    (hD2 : Dg ≤ ENNReal.ofReal c2 * (ENNReal.ofReal N * h ^ 2 + ENNReal.ofReal q * R ^ 2))
    (hD3 : Og ≤ 4 * X)
    (hA : X ≤ ENNReal.ofReal cA * (ENNReal.ofReal (Real.sqrt (q / 2) * Real.sqrt N) * Zg +
      ENNReal.ofReal (q / 2 * (N : ℝ) ^ (1 / (q / 2))) * Φg))
    (hZ : Zg ≤ o * M)
    (hB : Φg ≤ ENNReal.ofReal cB * (ENNReal.ofReal (Real.sqrt (q / 2) * Real.sqrt N) * Rg +
      ENNReal.ofReal (q / 2 * (N : ℝ) ^ (1 / (q / 2))) * Hg))
    (hC1 : Rg ≤ (o * R) ^ (1 - 2 / (q / 2)) * (o * h) ^ (2 / (q / 2)))
    (hC2 : Hg ≤ (R ^ 2) ^ (1 - 2 / (q / 2)) * (o * h) ^ (2 / (q / 2))) :
    m ^ 2 ≤ ENNReal.ofReal (2 * c2 + 4 * cA + 56 * cA * cB) *
      ((ENNReal.ofReal (Real.sqrt N) * h + ENNReal.ofReal (Real.sqrt q * Real.sqrt N) * o +
          ENNReal.ofReal q * R) ^ 2 +
        (ENNReal.ofReal (Real.sqrt N) * h + ENNReal.ofReal (Real.sqrt q * Real.sqrt N) * o +
          ENNReal.ofReal q * R) * M) := by
  have hp : 2 ≤ q / 2 := by linarith
  set p := q / 2 with hpdef
  have hp0 : 0 ≤ p := by linarith
  have hq0 : 0 ≤ q := by linarith
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  set a := ENNReal.ofReal (Real.sqrt N) * h + ENNReal.ofReal (Real.sqrt q * Real.sqrt N) * o +
          ENNReal.ofReal q * R with hadef
  set x1 := ENNReal.ofReal (Real.sqrt N) * h with hx1
  set x2 := ENNReal.ofReal (Real.sqrt q * Real.sqrt N) * o with hx2
  set x3 := ENNReal.ofReal q * R with hx3
  have h1a : x1 ≤ a := by rw [hadef]; exact (le_self_add).trans le_self_add
  have h2a : x2 ≤ a := by rw [hadef]; exact (le_add_self (a := x2) (b := x1)).trans le_self_add
  have h3a : x3 ≤ a := by rw [hadef]; exact le_add_self
  have hxa : ∀ u v : ℝ≥0∞, u ≤ a → v ≤ a → u * v ≤ a ^ 2 := fun u v hu hv => by
    rw [sq]; exact mul_le_mul' hu hv
  -- coefficient inequalities
  have hsq : Real.sqrt p ≤ Real.sqrt q := Real.sqrt_le_sqrt (by linarith)
  have hs_le : ENNReal.ofReal (Real.sqrt p * Real.sqrt N) ≤ ENNReal.ofReal (Real.sqrt q * Real.sqrt N) :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hsq (Real.sqrt_nonneg _))
  have hT1 : ENNReal.ofReal (p ^ (3 / 2 : ℝ) * Real.sqrt N) * (o * R) ≤ x2 * x3 := by
    have e : p ^ (3 / 2 : ℝ) = p * Real.sqrt p := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hp0 (by norm_num)]; norm_num
    have : ENNReal.ofReal (p ^ (3 / 2 : ℝ) * Real.sqrt N) ≤
        ENNReal.ofReal (Real.sqrt q * Real.sqrt N) * ENNReal.ofReal q := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [e]
      have := Real.sqrt_nonneg p
      have := Real.sqrt_nonneg N
      nlinarith [mul_nonneg this (Real.sqrt_nonneg p), mul_nonneg hp0 (Real.sqrt_nonneg p), mul_nonneg (mul_nonneg hq0 (Real.sqrt_nonneg p)) (Real.sqrt_nonneg ↑N), mul_nonneg (sub_nonneg.2 (show p ≤ q by linarith)) (mul_nonneg (Real.sqrt_nonneg p) (Real.sqrt_nonneg ↑N)), mul_nonneg hq0 (mul_nonneg (sub_nonneg.2 hsq) (Real.sqrt_nonneg ↑N))]
    calc _ ≤ (ENNReal.ofReal (Real.sqrt q * Real.sqrt N) * ENNReal.ofReal q) * (o * R) :=
          mul_le_mul' this le_rfl
      _ = x2 * x3 := by rw [hx2, hx3]; ring
  have hT2 : ENNReal.ofReal (Real.sqrt p * N) * (o * h) ≤ x2 * x1 := by
    have : ENNReal.ofReal (Real.sqrt p * N) ≤
        ENNReal.ofReal (Real.sqrt q * Real.sqrt N) * ENNReal.ofReal (Real.sqrt N) := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hNN : (N : ℝ) = Real.sqrt N * Real.sqrt N := (Real.mul_self_sqrt hN0).symm
      calc Real.sqrt p * N = Real.sqrt p * (Real.sqrt N * Real.sqrt N) := by rw [← hNN]
        _ ≤ Real.sqrt q * (Real.sqrt N * Real.sqrt N) :=
          mul_le_mul_of_nonneg_right hsq (by positivity)
        _ = _ := by ring
    calc _ ≤ (ENNReal.ofReal (Real.sqrt q * Real.sqrt N) * ENNReal.ofReal (Real.sqrt N)) * (o * h) :=
          mul_le_mul' this le_rfl
      _ = x2 * x1 := by rw [hx2, hx1]; ring
  have hT3 : ENNReal.ofReal (p ^ 2) * R ^ 2 ≤ x3 * x3 := by
    have : ENNReal.ofReal (p ^ 2) ≤ ENNReal.ofReal q * ENNReal.ofReal q := by
      rw [← ENNReal.ofReal_mul hq0]
      exact ENNReal.ofReal_le_ofReal (by nlinarith)
    calc _ ≤ (ENNReal.ofReal q * ENNReal.ofReal q) * R ^ 2 := mul_le_mul' this le_rfl
      _ = x3 * x3 := by rw [hx3]; ring
  -- Young
  have hY1 := glz_young_row hp N (o * R) (o * h)
  have hY2 := glz_young_sup hp N (R ^ 2) (o * h)
  have hΦ : ENNReal.ofReal (p * (N : ℝ) ^ (1 / p)) * Φg ≤ ENNReal.ofReal cB * (14 * a ^ 2) := by
    calc ENNReal.ofReal (p * (N : ℝ) ^ (1 / p)) * Φg
        ≤ ENNReal.ofReal (p * (N : ℝ) ^ (1 / p)) * (ENNReal.ofReal cB *
            (ENNReal.ofReal (Real.sqrt p * Real.sqrt N) * Rg +
              ENNReal.ofReal (p * (N : ℝ) ^ (1 / p)) * Hg)) := mul_le_mul' le_rfl hB
      _ = ENNReal.ofReal cB * (ENNReal.ofReal (p * (N : ℝ) ^ (1 / p)) *
            ENNReal.ofReal (Real.sqrt p * Real.sqrt N) * Rg +
            ENNReal.ofReal (p * (N : ℝ) ^ (1 / p)) *
            ENNReal.ofReal (p * (N : ℝ) ^ (1 / p)) * Hg) := by ring
      _ ≤ ENNReal.ofReal cB * (3 * (ENNReal.ofReal (p ^ (3 / 2 : ℝ) * Real.sqrt N) * (o * R) +
            ENNReal.ofReal (Real.sqrt p * N) * (o * h)) +
            4 * (ENNReal.ofReal (p ^ 2) * R ^ 2 + ENNReal.ofReal (Real.sqrt p * N) * (o * h))) := by
          refine mul_le_mul' le_rfl (add_le_add ?_ ?_)
          · refine le_trans (mul_le_mul' le_rfl hC1) (hY1.trans ?_)
            refine mul_le_mul' le_rfl (add_le_add ?_ ?_) <;> rw [mul_comm]
          · refine le_trans (mul_le_mul' le_rfl hC2) (hY2.trans ?_)
            exact mul_le_mul' le_rfl (add_le_add (by rw [mul_comm]) (by rw [mul_comm]))
      _ ≤ ENNReal.ofReal cB * (3 * (a ^ 2 + a ^ 2) + 4 * (a ^ 2 + a ^ 2)) := by
          refine mul_le_mul' le_rfl (add_le_add (mul_le_mul' le_rfl (add_le_add ?_ ?_))
            (mul_le_mul' le_rfl (add_le_add ?_ ?_)))
          · exact hT1.trans (hxa _ _ h2a h3a)
          · exact hT2.trans (hxa _ _ h2a h1a)
          · exact hT3.trans (hxa _ _ h3a h3a)
          · exact hT2.trans (hxa _ _ h2a h1a)
      _ = ENNReal.ofReal cB * (14 * a ^ 2) := by ring
  have hX : X ≤ ENNReal.ofReal cA * (a * M + 14 * ENNReal.ofReal cB * a ^ 2) := by
    refine hA.trans (mul_le_mul' le_rfl ?_)
    refine add_le_add ?_ ?_
    · calc ENNReal.ofReal (Real.sqrt p * Real.sqrt N) * Zg
          ≤ ENNReal.ofReal (Real.sqrt q * Real.sqrt N) * (o * M) := mul_le_mul' hs_le hZ
        _ = x2 * M := by rw [hx2]; ring
        _ ≤ a * M := mul_le_mul' h2a le_rfl
    · calc _ ≤ _ := hΦ
        _ = 14 * ENNReal.ofReal cB * a ^ 2 := by ring
  have hNh : ENNReal.ofReal N * h ^ 2 ≤ a ^ 2 := by
    have : ENNReal.ofReal N = ENNReal.ofReal (Real.sqrt N) * ENNReal.ofReal (Real.sqrt N) := by
      rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _), Real.mul_self_sqrt hN0]
    calc _ = x1 * x1 := by rw [this, hx1]; ring
      _ ≤ _ := hxa _ _ h1a h1a
  have hqR : ENNReal.ofReal q * R ^ 2 ≤ a ^ 2 := by
    have : ENNReal.ofReal q ≤ ENNReal.ofReal q * ENNReal.ofReal q := by
      refine le_mul_of_one_le_left' ?_
      exact (by simpa using ENNReal.ofReal_le_ofReal (show (1 : ℝ) ≤ q by linarith))
    calc _ ≤ (ENNReal.ofReal q * ENNReal.ofReal q) * R ^ 2 := mul_le_mul' this le_rfl
      _ = x3 * x3 := by rw [hx3]; ring
      _ ≤ _ := hxa _ _ h3a h3a
  have hD2' : Dg ≤ ENNReal.ofReal c2 * (2 * a ^ 2) :=
    hD2.trans (mul_le_mul' le_rfl (by
      calc _ ≤ a ^ 2 + a ^ 2 := add_le_add hNh hqR
        _ = 2 * a ^ 2 := by ring))
  have hK : ENNReal.ofReal (2 * c2 + 4 * cA + 56 * cA * cB) =
      ENNReal.ofReal (2 * c2) + ENNReal.ofReal (4 * cA) + ENNReal.ofReal (56 * cA * cB) := by
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity) (by positivity)]
  have e2 : ENNReal.ofReal (2 * c2) = 2 * ENNReal.ofReal c2 := by
    rw [ENNReal.ofReal_mul (by norm_num)]; simp
  have e4 : ENNReal.ofReal (4 * cA) = 4 * ENNReal.ofReal cA := by
    rw [ENNReal.ofReal_mul (by norm_num)]; simp
  have e56 : ENNReal.ofReal (56 * cA * cB) = 56 * ENNReal.ofReal cA * ENNReal.ofReal cB := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num)]
    simp
  rw [hK, e2, e4, e56]
  calc m ^ 2 ≤ Dg + Og := hD1
    _ ≤ ENNReal.ofReal c2 * (2 * a ^ 2) + 4 * (ENNReal.ofReal cA *
          (a * M + 14 * ENNReal.ofReal cB * a ^ 2)) :=
        add_le_add hD2' (hD3.trans (mul_le_mul' le_rfl hX))
    _ = (2 * ENNReal.ofReal c2 + 56 * ENNReal.ofReal cA * ENNReal.ofReal cB) * a ^ 2 +
          4 * ENNReal.ofReal cA * (a * M) := by ring
    _ ≤ (2 * ENNReal.ofReal c2 + 4 * ENNReal.ofReal cA + 56 * ENNReal.ofReal cA * ENNReal.ofReal cB) *
          (a ^ 2 + a * M) := by
        have u1 : (2 * ENNReal.ofReal c2 + 56 * ENNReal.ofReal cA * ENNReal.ofReal cB) ≤
            (2 * ENNReal.ofReal c2 + 4 * ENNReal.ofReal cA + 56 * ENNReal.ofReal cA * ENNReal.ofReal cB) := by
          rw [add_right_comm]; exact le_self_add
        have u2 : 4 * ENNReal.ofReal cA ≤
            (2 * ENNReal.ofReal c2 + 4 * ENNReal.ofReal cA + 56 * ENNReal.ofReal cA * ENNReal.ofReal cB) := by
          exact (le_add_self (a := 4 * ENNReal.ofReal cA) (b := 2 * ENNReal.ofReal c2)).trans le_self_add
        calc _ ≤ (2 * ENNReal.ofReal c2 + 4 * ENNReal.ofReal cA + 56 * ENNReal.ofReal cA * ENNReal.ofReal cB) * a ^ 2 +
              (2 * ENNReal.ofReal c2 + 4 * ENNReal.ofReal cA + 56 * ENNReal.ofReal cA * ENNReal.ofReal cB) * (a * M) :=
              add_le_add (mul_le_mul' u1 le_rfl) (mul_le_mul' u2 le_rfl)
          _ = _ := by ring

/-- D-step (assembly, `q ≥ 4`, `p = q/2`): for every `J`,
`‖Z_J‖_q² ≤ K (a² + a sup_{J'} ‖Z_{J'}‖_q)`, `a = √N ‖H‖₂ + √q √N ‖H‖_op + q ‖H‖_row`.
Chain: `colMoment_sq_le`; `glz_diag_moment`; `eLpNorm_offdiag_le_partition` (with `g = kerGram`,
giving `I ⊆ J`); `eLpNorm_disjoint_decouple` (`I`, `J \ I`); `glz_cond_rosenthal` at `p` with
`Ω = Fin N → α`, `F z w = ∑_{k∈J\I} g(z, w_k)` (centred by G2, G4; bounded by G3); then
`Zg ≤ ‖H‖_op colMoment_H(J\I, p) ≤ ‖H‖_op colMoment_H(J\I, q) ≤ ‖H‖_op M` (G6, G7, `le_iSup`);
`glz_row_rosenthal` at `p` for `g` with `J \ I`; `glz_interp_row`, `glz_interp_sup` for `g` with
G9--G11 (monotonicity of `rpow`, exponents `≥ 0`); finally `glz_Z_step_arith`. -/
theorem glz_Z_sq_step :
    ∃ K : ℝ, 0 < K ∧ ∀ (α : Type u) [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
      (N : ℕ) (_ : 1 ≤ N) (q : ℝ) (_ : 4 ≤ q) (H : α → α → ℝ)
      (_ : Measurable (Function.uncurry H)) (_ : ∀ z z', H z z' = H z' z)
      (_ : ∀ z, ∫ z', H z z' ∂μ = 0) (_ : supNorm H < ⊤) (J : Finset (Fin N)),
      colMoment μ H N J q ^ 2 ≤ ENNReal.ofReal K *
        ((ENNReal.ofReal (Real.sqrt N) * HNorm2 μ H +
            ENNReal.ofReal (Real.sqrt q * Real.sqrt N) * opNormL2 μ H +
            ENNReal.ofReal q * rowNorm μ H) ^ 2 +
          (ENNReal.ofReal (Real.sqrt N) * HNorm2 μ H +
            ENNReal.ofReal (Real.sqrt q * Real.sqrt N) * opNormL2 μ H +
            ENNReal.ofReal q * rowNorm μ H) * ⨆ J' : Finset (Fin N), colMoment μ H N J' q) := by
    classical
  obtain ⟨c2, hc2, hdiag⟩ := glz_diag_moment.{u}
  obtain ⟨cA, hcA, hcond⟩ := glz_cond_rosenthal.{u}
  obtain ⟨cB, hcB, hrow⟩ := glz_row_rosenthal.{u}
  refine ⟨2 * c2 + 4 * cA + 56 * cA * cB, by positivity, ?_⟩
  intro α _ μ _ N hN q hq H hm hs hc hsup J
  set ν := Measure.pi fun _ : Fin N => μ with hν
  set B := (supNorm H).toReal with hBdef
  have hB : ∀ z y, |H z y| ≤ B := abs_le_toReal_supNorm H hsup
  have hq2 : 2 ≤ q := by linarith
  have hp : 2 ≤ q / 2 := by linarith
  set g := kerGram μ H with hg
  have hgm : Measurable (Function.uncurry g) := measurable_kerGram μ H hm
  have hgB : ∀ z y, |g z y| ≤ B ^ 2 := abs_kerGram_le μ H hm B hB
  -- Step 1: Z² ≤ D + O
  have h1 := colMoment_sq_le μ H hm B hB hq2 J
  have hD := hdiag α μ N q hq2 H hm hs hsup J
  -- Step 2: partition
  obtain ⟨I, hIJ, hO⟩ := eLpNorm_offdiag_le_partition ν g hgm J
    (p := ENNReal.ofReal (q / 2)) (ENNReal.one_le_ofReal.2 (by linarith))
  -- Step 3: decoupling
  have hdis : Disjoint I (J \ I) := Finset.disjoint_sdiff
  have hdec := eLpNorm_disjoint_decouple μ g hgm hdis (ENNReal.ofReal (q / 2))
  -- Step 4: conditional Rosenthal
  set F : α → (Fin N → α) → ℝ := fun z w => ∑ k ∈ J \ I, g z (w k) with hF
  have hFm : Measurable (Function.uncurry F) := by
    refine Finset.measurable_sum _ fun k _ => ?_
    exact hgm.comp (measurable_fst.prodMk ((measurable_pi_apply k).comp measurable_snd))
  have hFB : ∀ z w, |F z w| ≤ ((J \ I).card : ℝ) * B ^ 2 := by
    intro z w
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ k ∈ J \ I, |g z (w k)| ≤ ∑ _k ∈ J \ I, B ^ 2 := Finset.sum_le_sum fun k _ => hgB _ _
      _ = _ := by simp
  have hgc : ∀ y', ∫ z, g z y' ∂μ = 0 := fun y' => by
    have : (fun z => g z y') = fun z => g y' z := funext fun z => kerGram_symm μ H z y'
    rw [this]; exact integral_kerGram_eq_zero μ H hm B hB hc y'
  have hFc : ∀ w, ∫ z, F z w ∂μ = 0 := by
    intro w
    simp only [hF]
    rw [integral_finsetSum]
    · exact Finset.sum_eq_zero fun k _ => hgc _
    · intro k _
      have hmk : Measurable (fun z => g z (w k)) := hgm.comp (measurable_id.prodMk measurable_const)
      exact Integrable.of_bound (C := B ^ 2) hmk.aestronglyMeasurable
        (Filter.Eventually.of_forall fun z => by simpa using hgB z (w k))
  have hA := hcond α μ (Fin N → α) ν N I F hFm _ hFB hFc (q / 2) hp
  have hBr := hrow α μ N (J \ I) g hgm (B ^ 2) hgB
    (fun z => integral_kerGram_eq_zero μ H hm B hB hc z) (q / 2) hp
  -- bounds for Zg
  set M := ⨆ J' : Finset (Fin N), colMoment μ H N J' q with hM
  have hZ : (∫⁻ w, eLpNorm (fun z => F z w) 2 μ ^ (q / 2) ∂ν) ^ (1 / (q / 2)) ≤
      opNormL2 μ H * M := by
    have e : (∫⁻ w, eLpNorm (fun z => F z w) 2 μ ^ (q / 2) ∂ν) ^ (1 / (q / 2)) =
        colMoment μ g N (J \ I) (q / 2) := rfl
    rw [e]
    refine (colMoment_kerGram_le μ H hm hs B hB (J \ I) (by linarith)).trans ?_
    refine mul_le_mul_right ?_ _
    exact (colMoment_mono μ H hm N (J \ I) (by linarith) (by linarith)).trans
      (le_iSup (fun J' => colMoment μ H N J' q) (J \ I))
  have hexp : 0 ≤ 1 - 2 / (q / 2) := by
    rw [sub_nonneg, div_le_one (by linarith)]; linarith
  have hexp2 : 0 ≤ 2 / (q / 2) := by positivity
  have hC1 : (∫⁻ z, eLpNorm (fun y => g z y) 2 μ ^ (q / 2) ∂μ) ^ (1 / (q / 2)) ≤
      (opNormL2 μ H * rowNorm μ H) ^ (1 - 2 / (q / 2)) *
        (opNormL2 μ H * HNorm2 μ H) ^ (2 / (q / 2)) := by
    refine (glz_interp_row μ g hgm hp).trans ?_
    exact mul_le_mul' (ENNReal.rpow_le_rpow (rowNorm_kerGram_le μ H hm hs B hB) hexp)
      (ENNReal.rpow_le_rpow (HNorm2_kerGram_le μ H hm hs B hB) hexp2)
  have hC2 : eLpNorm (fun p : α × α => g p.1 p.2) (ENNReal.ofReal (q / 2)) (μ.prod μ) ≤
      (rowNorm μ H ^ 2) ^ (1 - 2 / (q / 2)) * (opNormL2 μ H * HNorm2 μ H) ^ (2 / (q / 2)) := by
    refine (glz_interp_sup μ g hgm hp).trans ?_
    exact mul_le_mul' (ENNReal.rpow_le_rpow (supNorm_kerGram_le μ H hm hs B hB) hexp)
      (ENNReal.rpow_le_rpow (HNorm2_kerGram_le μ H hm hs B hB) hexp2)
  have hfin := glz_Z_step_arith (q := q) hq N hc2.le hcA.le hcB.le
    (colMoment μ H N J q) _ _ _ _ _ _ _ M (HNorm2 μ H) (opNormL2 μ H) (rowNorm μ H)
    h1 hD hO (hdec.trans_le hA) hZ hBr hC1 hC2
  exact hfin

/-- Absorption (pure `ℝ≥0∞` algebra): `M := sup_i m_i < ⊤` and `m_i² ≤ K (a² + a M)` for all `i`
give `M² ≤ K (a² + a M)`, hence `M ≤ (K + 1) a` (if `M > (K+1) a` then
`M² > (K+1) a M ≥ K a M + K a²`). -/
theorem glz_absorb_arith {ι : Type*} (m : ι → ℝ≥0∞) (a : ℝ≥0∞) {K : ℝ} (hK : 0 ≤ K)
    (hM : ⨆ i, m i < ⊤) (h : ∀ i, m i ^ 2 ≤ ENNReal.ofReal K * (a ^ 2 + a * ⨆ i, m i)) :
    ⨆ i, m i ≤ ENNReal.ofReal (K + 1) * a := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  set M := ⨆ i, m i with hMdef
  have hM2 : M ^ 2 ≤ ENNReal.ofReal K * (a ^ 2 + a * M) := by
    rw [hMdef, ENNReal.iSup_pow]
    exact iSup_le h
  by_cases ha : a = ⊤
  · rw [ha, ENNReal.mul_top (by simp; linarith)]
    exact le_top
  have hMt : M ≠ ⊤ := hM.ne
  lift M to NNReal using hMt with M'
  lift a to NNReal using ha with a'
  have hK1 : (0 : ℝ) ≤ K := hK
  by_contra hcon
  push_neg at hcon
  have h1 : ((K + 1) * a' : ℝ) < M' := by
    have : ENNReal.ofReal (K + 1) * (a' : ℝ≥0∞) = ENNReal.ofReal ((K + 1) * a') := by
      rw [ENNReal.ofReal_mul (by linarith), ENNReal.ofReal_coe_nnreal]
    rw [this] at hcon
    exact (ENNReal.ofReal_lt_coe_iff (by positivity)).1 hcon |>.trans_eq' rfl |> fun h => by
      simpa using h
  have h2 : (M' : ℝ) ^ 2 ≤ K * ((a' : ℝ) ^ 2 + a' * M') := by
    have := hM2
    have e : (ENNReal.ofReal K * ((a' : ℝ≥0∞) ^ 2 + a' * M')) =
        ENNReal.ofReal (K * ((a' : ℝ) ^ 2 + a' * M')) := by
      rw [ENNReal.ofReal_mul hK1, ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal]
    rw [e] at this
    have h3 : ((M' ^ 2 : NNReal) : ℝ≥0∞) ≤ ENNReal.ofReal (K * ((a' : ℝ) ^ 2 + a' * M')) := by
      simpa using this
    rw [← ENNReal.ofReal_coe_nnreal] at h3
    have := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h3
    simpa using this
  have ha0 : (0 : ℝ) ≤ a' := a'.2
  have hM0 : (0 : ℝ) ≤ M' := M'.2
  nlinarith [mul_nonneg ha0 hM0, mul_nonneg hK1 ha0, mul_nonneg hK1 hM0, mul_self_nonneg (a' : ℝ)]

/-- The column moment bound for `q ≥ 4` (absorption of `glz_Z_sq_step`). -/
theorem glz_Z_moment_ge4 :
    ∃ C : ℝ, 0 < C ∧ ∀ (α : Type u) [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
      (N : ℕ) (_ : 1 ≤ N) (q : ℝ) (_ : 4 ≤ q) (H : α → α → ℝ)
      (_ : Measurable (Function.uncurry H)) (_ : ∀ z z', H z z' = H z' z)
      (_ : ∀ z, ∫ z', H z z' ∂μ = 0) (_ : supNorm H < ⊤) (J : Finset (Fin N)),
      colMoment μ H N J q ≤ ENNReal.ofReal C *
        (ENNReal.ofReal (Real.sqrt N) * HNorm2 μ H +
          ENNReal.ofReal (Real.sqrt q * Real.sqrt N) * opNormL2 μ H +
          ENNReal.ofReal q * rowNorm μ H) := by
  obtain ⟨K, hK, hstep⟩ := glz_Z_sq_step.{u}
  refine ⟨K + 1, by linarith, ?_⟩
  intro α _ μ _ N hN q hq H hm hs hc hsup J
  have hfin := iSup_colMoment_lt_top μ H hm hsup N (by linarith : (0 : ℝ) < q)
  exact (le_iSup (fun J' => colMoment μ H N J' q) J).trans
    (glz_absorb_arith (fun J' => colMoment μ H N J' q) _ hK.le hfin
      (fun J' => hstep α μ N hN q hq H hm hs hc hsup J'))

/-- Arithmetic for `2 ≤ q < 4`: `√4 = 2 ≤ 2 √q` and `4 ≤ 2 q`. -/
theorem glz_Z_small_arith {q : ℝ} (hq : 2 ≤ q) (N : ℕ) {C : ℝ} (hC : 0 ≤ C) (h o R : ℝ≥0∞) :
    ENNReal.ofReal C * (ENNReal.ofReal (Real.sqrt N) * h +
        ENNReal.ofReal (Real.sqrt 4 * Real.sqrt N) * o + ENNReal.ofReal 4 * R) ≤
      ENNReal.ofReal (2 * C) * (ENNReal.ofReal (Real.sqrt N) * h +
        ENNReal.ofReal (Real.sqrt q * Real.sqrt N) * o + ENNReal.ofReal q * R) := by
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
  have hsq : (1 : ℝ) ≤ Real.sqrt q := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by linarith)
  have e1 : ENNReal.ofReal (Real.sqrt 4 * Real.sqrt N) ≤
      2 * ENNReal.ofReal (Real.sqrt q * Real.sqrt N) := by
    rw [h4, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by nlinarith [Real.sqrt_nonneg (N : ℝ)])
  have e2 : ENNReal.ofReal 4 ≤ 2 * ENNReal.ofReal q := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have e0 : ENNReal.ofReal (2 * C) = ENNReal.ofReal C * 2 := by
    rw [ENNReal.ofReal_mul (by norm_num)]; rw [mul_comm]; simp
  rw [e0, mul_assoc]
  refine mul_le_mul_right (a := ENNReal.ofReal C) ?_ 
  calc ENNReal.ofReal (Real.sqrt N) * h + ENNReal.ofReal (Real.sqrt 4 * Real.sqrt N) * o +
        ENNReal.ofReal 4 * R
      ≤ 2 * (ENNReal.ofReal (Real.sqrt N) * h) +
        2 * ENNReal.ofReal (Real.sqrt q * Real.sqrt N) * o + 2 * ENNReal.ofReal q * R := by
        refine add_le_add (add_le_add ?_ ?_) ?_
        · exact le_mul_of_one_le_left' (by norm_num)
        · exact mul_le_mul' e1 le_rfl
        · exact mul_le_mul' e2 le_rfl
    _ = _ := by ring

/-- Column moment bound (replaces Talagrand's inequality in [GLZ, (3.12)]): for `q ≥ 2`,
`‖Z_J‖_q ≤ C (√N ‖H‖₂ + √q √N ‖H‖_op + q ‖H‖_row)`. -/
theorem glz_Z_moment :
    ∃ C : ℝ, 0 < C ∧ ∀ (α : Type u) [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
      (N : ℕ) (_ : 1 ≤ N) (q : ℝ) (_ : 2 ≤ q) (H : α → α → ℝ)
      (_ : Measurable (Function.uncurry H)) (_ : ∀ z z', H z z' = H z' z)
      (_ : ∀ z, ∫ z', H z z' ∂μ = 0) (_ : supNorm H < ⊤) (J : Finset (Fin N)),
      colMoment μ H N J q ≤ ENNReal.ofReal C *
        (ENNReal.ofReal (Real.sqrt N) * HNorm2 μ H +
          ENNReal.ofReal (Real.sqrt q * Real.sqrt N) * opNormL2 μ H +
          ENNReal.ofReal q * rowNorm μ H) := by
  obtain ⟨C, hC, h4⟩ := glz_Z_moment_ge4.{u}
  refine ⟨2 * C, by positivity, ?_⟩
  intro α _ μ _ N hN q hq H hm hs hc hsup J
  by_cases hq4 : 4 ≤ q
  · exact (h4 α μ N hN q hq4 H hm hs hc hsup J).trans
      (mul_le_mul_left (ENNReal.ofReal_le_ofReal (by linarith)) _)
  · exact (colMoment_mono μ H hm N J (by linarith : (0 : ℝ) < q) (by linarith : q ≤ 4)).trans
      ((h4 α μ N hN 4 le_rfl H hm hs hc hsup J).trans (glz_Z_small_arith hq N hC.le _ _ _))

end CoulombCutoff
