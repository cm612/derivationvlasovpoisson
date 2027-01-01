module

public import VPFPChaos.Tracking.Interface.F3
public import VPFPChaos.Tracking.F3.KaBound
public import VPFPChaos.Tracking.A1.Mollifier
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Block F3: `φ_a`-averaging inequalities for the Volterra estimate

This file proves the deterministic analytic inputs to the `eq:volterra` derivation
(`VPFP-tracking.tex` L417--424):

* `trkF3_lintegral_phiA_shift`: `∫⁻ x, ofReal (φ_a (X - x)) = 1`;
* `trkF3_phiA_lintegral_rpow_le`: the probability-density Jensen inequality
  `(∫ φ_a (X - x) g x) ^ r ≤ ∫ φ_a (X - x) g x ^ r` for `r ≥ 1`;
* `trkF3_weighted_holder_real`: the finite weighted Hölder inequality (in `ℝ≥0∞`)
  used for both `Q_{s,t}` and the mollification estimate.

The probabilistic inputs (H4 `eq:joint`, F2 response and tails) and the operator norm
of `DK` (A2) are not assumed here; the remaining obligations of block F3 are listed in
the report.
-/

@[expose] public section

namespace VPFPChaos.Tracking.F3

open VPFPChaos
open VPFPChaos.Tracking
open VPFPChaos.Tracking.Interface
open VPFPChaos.Tracking.A1
open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal BigOperators

/-- The `F1` rescaled mollifier has unit integral under reflection about `X`. -/
lemma trkF3_integral_phiA_shift {φ : Pos → ℝ} (hφ : trkF1_Mollifier φ) {a : ℝ} (ha : 0 < a)
    (X : Pos) : ∫ x : Pos, trkF1_phiA φ a (X - x) = 1 := by
  have hφ1 : trkA1_Mollifier φ := trkF3_F1_mollifier_A1 hφ
  have hneg_phi : ∀ z : Pos, trkF1_phiA φ a (-z) = trkF1_phiA φ a z :=
    fun z => trkA1_twoBall_phiA_neg hφ1 ha z
  have h1 : (∫ x : Pos, trkF1_phiA φ a (X - x)) =
      ∫ x : Pos, trkF1_phiA φ a (x - X) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    rw [show X - x = -(x - X) by abel, hneg_phi (x - X)]
  have h2 : (∫ x : Pos, trkF1_phiA φ a (x - X)) =
      ∫ x : Pos, trkF1_phiA φ a x := by
    have hshift := integral_add_left_eq_self (μ := volume) (trkF1_phiA φ a) (-X)
    simpa [sub_eq_add_neg, add_comm] using hshift
  exact h1.trans (h2.trans (trkA1_phiA_integral hφ1 ha))

/-- The `lintegral` of `ofReal (φ_a (X - x))` is `1`. -/
lemma trkF3_lintegral_phiA_shift {φ : Pos → ℝ} (hφ : trkF1_Mollifier φ) {a : ℝ}
    (ha : 0 < a) (X : Pos) :
    ∫⁻ x : Pos, ENNReal.ofReal (trkF1_phiA φ a (X - x)) ∂volume = 1 := by
  have hφ1 : trkA1_Mollifier φ := trkF3_F1_mollifier_A1 hφ
  have hint : Integrable (fun x : Pos => trkF1_phiA φ a (X - x)) volume := by
    have h1 : Integrable (fun x : Pos => trkF1_phiA φ a (x - X)) volume := by
      change Integrable (fun x : Pos => trkA1_phiA φ a (x - X)) volume
      simpa [sub_eq_add_neg, add_comm] using
        (trkA1_phiA_integrable hφ1 ha).comp_add_left (-X)
    refine h1.congr (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    have hneg_phi : ∀ z : Pos, trkF1_phiA φ a (-z) = trkF1_phiA φ a z :=
      fun z => trkA1_twoBall_phiA_neg hφ1 ha z
    rw [show X - x = -(x - X) by abel, hneg_phi (x - X)]
  have hnn : 0 ≤ᵐ[volume] (fun x : Pos => trkF1_phiA φ a (X - x)) :=
    Filter.Eventually.of_forall fun x => trkA1_phiA_nonneg hφ1 ha _
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, trkF3_integral_phiA_shift hφ ha X]
  simp

/-- **Density Jensen inequality**: for a probability density `φ_a (X - ·)` and `r ≥ 1`,
`(∫ φ_a (X - x) g x) ^ r ≤ ∫ φ_a (X - x) g x ^ r`. -/
theorem trkF3_phiA_lintegral_rpow_le
    {φ : Pos → ℝ} (hφ : trkF1_Mollifier φ) {a : ℝ} (ha : 0 < a)
    {r : ℝ} (hr : 1 ≤ r) (X : Pos) {g : Pos → ℝ≥0∞}
    (hg : AEMeasurable g volume) :
    (∫⁻ x : Pos, ENNReal.ofReal (trkF1_phiA φ a (X - x)) * g x ∂volume) ^ r ≤
      ∫⁻ x : Pos, ENNReal.ofReal (trkF1_phiA φ a (X - x)) * (g x) ^ r ∂volume := by
  by_cases hr1 : r = 1
  · subst hr1
    simp
  have hrgt : 1 < r := lt_of_le_of_ne hr (Ne.symm hr1)
  have hφ1 : trkA1_Mollifier φ := trkF3_F1_mollifier_A1 hφ
  let A : Pos → ℝ≥0∞ := fun x => ENNReal.ofReal (trkF1_phiA φ a (X - x))
  have hAcont : Continuous A := by
    have hcont : Continuous (fun x : Pos => trkF1_phiA φ a (X - x)) :=
      (trkA1_phiA_continuous hφ1 a).comp (continuous_const.sub continuous_id)
    exact ENNReal.continuous_ofReal.comp hcont
  have hA_meas : AEMeasurable A volume := hAcont.aemeasurable
  let p : ℝ := r.conjExponent
  have hpq : p.HolderConjugate r := (Real.HolderConjugate.conjExponent hrgt).symm
  have hpq' : 1 < p ∧ p⁻¹ + r⁻¹ = 1 := Real.holderConjugate_iff.mp hpq
  have hAx_ne_top : ∀ x, A x ≠ ∞ := fun x => ENNReal.ofReal_ne_top
  have hprod : ∀ x : Pos, A x * g x = A x ^ (1 / p) * (A x ^ (1 / r) * g x) := by
    intro x
    by_cases hAx : A x = 0
    · have h1p : 0 < 1 / p := one_div_pos.mpr (lt_trans zero_lt_one hpq'.1)
      have h1r : 0 < 1 / r := one_div_pos.mpr (lt_trans zero_lt_one hrgt)
      rw [hAx, ENNReal.zero_rpow_of_pos h1p, ENNReal.zero_rpow_of_pos h1r]
      simp
    · rw [one_div, one_div]
      calc A x * g x = A x ^ (1 : ℝ) * g x := by rw [ENNReal.rpow_one]
        _ = A x ^ (p⁻¹ + r⁻¹) * g x := by rw [hpq'.2]
        _ = (A x ^ p⁻¹ * A x ^ r⁻¹) * g x := by
            rw [ENNReal.rpow_add _ _ hAx (hAx_ne_top x)]
        _ = A x ^ p⁻¹ * (A x ^ r⁻¹ * g x) := by rw [mul_assoc]
  have hpow_p : ∀ x : Pos, (A x ^ (1 / p)) ^ p = A x := by
    intro x
    rw [one_div]
    exact ENNReal.rpow_inv_rpow (ne_of_gt (lt_trans zero_lt_one hpq'.1)) (A x)
  have hpow_r : ∀ x : Pos, (A x ^ (1 / r)) ^ r = A x := by
    intro x
    rw [one_div]
    exact ENNReal.rpow_inv_rpow (ne_of_gt (lt_trans zero_lt_one hrgt)) (A x)
  have hrpow_prod : ∀ x : Pos, (A x ^ (1 / r) * g x) ^ r = A x * (g x) ^ r := by
    intro x
    rw [ENNReal.mul_rpow_of_nonneg _ _ (le_trans zero_le_one hr)]
    rw [show (A x ^ (1 / r)) ^ r = A x from hpow_r x]
  have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq (μ := volume) hpq
    (AEMeasurable.pow_const hA_meas (1 / p))
    ((AEMeasurable.pow_const hA_meas (1 / r)).mul hg)
  have hholder' : ∫⁻ x : Pos, A x ^ (1 / p) * (A x ^ (1 / r) * g x) ∂volume ≤
      (∫⁻ x : Pos, A x ∂volume) ^ (1 / p) *
        (∫⁻ x : Pos, A x * (g x) ^ r ∂volume) ^ (1 / r) := by
    refine hholder.trans_eq ?_
    have h1 : ∫⁻ a : Pos, (A a ^ (1 / p)) ^ p ∂volume = ∫⁻ a : Pos, A a ∂volume :=
      lintegral_congr fun x => hpow_p x
    have h2 : ∫⁻ a : Pos, ((fun x => A x ^ (1 / r)) * g) a ^ r ∂volume =
        ∫⁻ a : Pos, A a * (g a) ^ r ∂volume := by
      refine lintegral_congr fun x => ?_
      show (A x ^ (1 / r) * g x) ^ r = A x * g x ^ r
      exact hrpow_prod x
    rw [h1, h2]
  have hAint : ∫⁻ x : Pos, A x ∂volume = 1 := trkF3_lintegral_phiA_shift hφ ha X
  rw [hAint, ENNReal.one_rpow] at hholder'
  have hleft : (∫⁻ x : Pos, A x * g x ∂volume) =
      ∫⁻ x : Pos, A x ^ (1 / p) * (A x ^ (1 / r) * g x) ∂volume :=
    lintegral_congr (fun x => hprod x)
  calc (∫⁻ x : Pos, A x * g x ∂volume) ^ r
      = (∫⁻ x : Pos, A x ^ (1 / p) * (A x ^ (1 / r) * g x) ∂volume) ^ r := by
          rw [hleft]
    _ ≤ ((∫⁻ x : Pos, A x * (g x) ^ r ∂volume) ^ (1 / r)) ^ r := by
          simpa using ENNReal.rpow_le_rpow hholder' (le_trans zero_le_one hr)
    _ = ∫⁻ x : Pos, A x * (g x) ^ r ∂volume := by
          rw [one_div]
          exact ENNReal.rpow_inv_rpow (ne_of_gt (lt_trans zero_lt_one hrgt)) _


/-- **Weighted Hölder on a finite set** (real form, `r ≥ 1`):
`∑ w_i f_i ≤ (∑ w_i)^{1-1/r} (∑ w_i f_i^r)^{1/r}` for nonnegative weights and values. -/
theorem trkF3_weighted_holder_real
    {ι : Type*} (S : Finset ι) {r : ℝ} (hr : 1 ≤ r)
    {w f : ι → ℝ} (hw : ∀ i ∈ S, 0 ≤ w i) (hf : ∀ i ∈ S, 0 ≤ f i) :
    ∑ i ∈ S, w i * f i ≤
      (∑ i ∈ S, w i) ^ (1 - 1 / r) * (∑ i ∈ S, w i * (f i) ^ r) ^ (1 / r) := by
  by_cases hr1 : r = 1
  · subst r
    simp
  have hrgt : 1 < r := lt_of_le_of_ne hr (Ne.symm hr1)
  let p : ℝ := r.conjExponent
  have hpq : p.HolderConjugate r := (Real.HolderConjugate.conjExponent hrgt).symm
  have hpq' : 1 < p ∧ p⁻¹ + r⁻¹ = 1 := Real.holderConjugate_iff.mp hpq
  have hp0 : 0 < p := lt_trans zero_lt_one hpq'.1
  have hr0 : 0 < r := lt_trans zero_lt_one hrgt
  have hpne : p ≠ 0 := hp0.ne'
  have hrne : r ≠ 0 := hr0.ne'
  let u : ι → ℝ := fun i => (w i) ^ (1 / p)
  let v : ι → ℝ := fun i => (w i) ^ (1 / r) * f i
  have hu : ∀ i ∈ S, 0 ≤ u i := fun i hi => Real.rpow_nonneg (hw i hi) _
  have hv : ∀ i ∈ S, 0 ≤ v i := fun i hi =>
    mul_nonneg (Real.rpow_nonneg (hw i hi) _) (hf i hi)
  have h := Real.inner_le_Lp_mul_Lq_of_nonneg S (f := u) (g := v) (p := p) (q := r) hpq hu hv
  have hL : ∑ i ∈ S, u i * v i = ∑ i ∈ S, w i * f i := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hwi := hw i hi
    by_cases h0 : w i = 0
    · have hpiv : p⁻¹ ≠ 0 := inv_ne_zero hpne
      have hriv : r⁻¹ ≠ 0 := inv_ne_zero hrne
      simp [u, v, h0, Real.zero_rpow hpiv, Real.zero_rpow hriv]
    · have hpos : 0 < w i := lt_of_le_of_ne hwi (Ne.symm h0)
      have hsum : (1 / p) + (1 / r) = 1 := by
        rw [one_div, one_div]
        exact hpq'.2
      calc u i * v i = w i ^ (1 / p) * (w i ^ (1 / r) * f i) := rfl
        _ = (w i ^ (1 / p) * w i ^ (1 / r)) * f i := by rw [mul_assoc]
        _ = (w i ^ (1 / p + 1 / r)) * f i := by rw [← Real.rpow_add hpos]
        _ = (w i ^ (1 : ℝ)) * f i := by rw [hsum]
        _ = w i * f i := by rw [Real.rpow_one]
  have hR1 : ∑ i ∈ S, u i ^ p = ∑ i ∈ S, w i := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hwi := hw i hi
    by_cases h0 : w i = 0
    · have hpiv : p⁻¹ ≠ 0 := inv_ne_zero hpne
      simp [u, h0, Real.zero_rpow hpiv, Real.zero_rpow hpne]
    · have hpos : 0 < w i := lt_of_le_of_ne hwi (Ne.symm h0)
      calc u i ^ p = (w i ^ (1 / p)) ^ p := rfl
        _ = w i ^ ((1 / p) * p) := by rw [Real.rpow_mul hwi]
        _ = w i ^ (1 : ℝ) := by
            congr 1
            rw [one_div, inv_mul_cancel₀ hpne]
        _ = w i := Real.rpow_one _
  have hR2 : ∑ i ∈ S, v i ^ r = ∑ i ∈ S, w i * (f i) ^ r := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hwi := hw i hi
    have hfi := hf i hi
    calc v i ^ r = (w i ^ (1 / r) * f i) ^ r := rfl
      _ = (w i ^ (1 / r)) ^ r * (f i) ^ r := by
          rw [Real.mul_rpow (Real.rpow_nonneg hwi _) hfi]
      _ = w i ^ ((1 / r) * r) * (f i) ^ r := by rw [Real.rpow_mul hwi]
      _ = w i * (f i) ^ r := by
          congr 1
          rw [one_div, inv_mul_cancel₀ hrne, Real.rpow_one]
  have hp_eq : 1 / p = 1 - 1 / r := by
    rw [one_div, one_div]
    have := hpq'.2
    linarith
  rw [hR1, hR2, hp_eq] at h
  rw [← hL]
  exact h

/-- The empirical fresh-cloud density `N⁻¹ ∑_i φ_a (x - X i)`. -/
noncomputable def trkF3_cloudDensity (φ : Pos → ℝ) (a : ℝ) (N : ℕ) {n : ℕ}
    (X : Fin n → Pos) (x : Pos) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin n, trkF1_phiA φ a (x - X i)

/-- `trkF3_M` is the cloud density at the fresh reference positions. -/
lemma trkF3_M_eq_cloudDensity (φ : Pos → ℝ) (a : ℝ) (N : ℕ)
    (G : trkF2_FlowMap) {n : ℕ} (Z : ℝ → Config n) (s t : ℝ)
    (w' : Fin n → C(ℝ≥0, Pos)) (x : Pos) :
    trkF3_M φ a N G Z s t w' x =
      trkF3_cloudDensity φ a N
        (fun i : Fin n => ((G s t (Z s i) (w' i)) t).1) x := rfl

/-- Linearity of `lintegral` over a finite sum of nonnegative measurable functions. -/
lemma trkF3_lintegral_finset_sum {ι : Type*} (S : Finset ι) (f : ι → Pos → ℝ≥0∞)
    (hf : ∀ i ∈ S, AEMeasurable (f i) volume) :
    ∫⁻ x : Pos, ∑ i ∈ S, f i x ∂volume = ∑ i ∈ S, ∫⁻ x : Pos, f i x ∂volume := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfa : AEMeasurable (f a) volume := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, AEMeasurable (f i) volume :=
      fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hsplit : (fun x : Pos => ∑ i ∈ insert a s, f i x) =
        fun x => f a x + ∑ i ∈ s, f i x := by
      funext x
      rw [Finset.sum_insert ha]
    rw [hsplit, lintegral_add_left' hfa, ih hfs, Finset.sum_insert ha]

/-- **Mollification `ℓ_N^r` estimate**: if the empirical density `N⁻¹ ∑ φ_a(· - X_i)` is
bounded by `B`, then for `r ≥ 1` and nonnegative measurable `g`,
`N⁻¹ ∑_i (∫ φ_a (X_i - x) g x) ^ r ≤ B ∫ g ^ r`. -/
theorem trkF3_phiA_conv_ellNorm_le
    {φ : Pos → ℝ} (hφ : trkF1_Mollifier φ) {a : ℝ} (ha : 0 < a)
    {N : ℕ} (hN : 1 ≤ N) {n : ℕ}
    (X : Fin n → Pos) {B : ℝ} (hM : ∀ x : Pos, trkF3_cloudDensity φ a N X x ≤ B)
    {r : ℝ} (hr : 1 ≤ r) (g : Pos → ℝ≥0∞) (hg : AEMeasurable g volume) :
    (N : ℝ≥0∞)⁻¹ * ∑ i : Fin n,
        (∫⁻ x : Pos, ENNReal.ofReal (trkF1_phiA φ a (X i - x)) * g x ∂volume) ^ r
      ≤ ENNReal.ofReal B * ∫⁻ x : Pos, (g x) ^ r ∂volume := by
  have hφ1 : trkA1_Mollifier φ := trkF3_F1_mollifier_A1 hφ
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hNne0 : (N : ℝ≥0∞) ≠ 0 := by
    have hNn : N ≠ 0 := by omega
    exact_mod_cast hNn
  have hNneTop : (N : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top N
  have hneg_phi : ∀ z : Pos, trkF1_phiA φ a (-z) = trkF1_phiA φ a z :=
    fun z => trkA1_twoBall_phiA_neg hφ1 ha z
  -- Jensen for each particle.
  have hJ : ∀ i : Fin n,
      (∫⁻ x : Pos, ENNReal.ofReal (trkF1_phiA φ a (X i - x)) * g x ∂volume) ^ r ≤
        ∫⁻ x : Pos, ENNReal.ofReal (trkF1_phiA φ a (X i - x)) * (g x) ^ r ∂volume :=
    fun i => trkF3_phiA_lintegral_rpow_le hφ ha hr (X i) hg
  -- Termwise measurability.
  have hmeas : ∀ i : Fin n,
      AEMeasurable (fun x : Pos => ENNReal.ofReal (trkF1_phiA φ a (X i - x)) * (g x) ^ r)
        volume := by
    intro i
    have hcont : Continuous (fun x : Pos => trkF1_phiA φ a (X i - x)) :=
      (trkA1_phiA_continuous hφ1 a).comp (continuous_const.sub continuous_id)
    exact (ENNReal.continuous_ofReal.comp hcont).aemeasurable.mul (hg.pow_const r)
  have hsumJ : ∑ i : Fin n,
        (∫⁻ x : Pos, ENNReal.ofReal (trkF1_phiA φ a (X i - x)) * g x ∂volume) ^ r ≤
      ∑ i : Fin n,
        ∫⁻ x : Pos, ENNReal.ofReal (trkF1_phiA φ a (X i - x)) * (g x) ^ r ∂volume :=
    Finset.sum_le_sum fun i _ => hJ i
  have hswap : ∑ i : Fin n,
        ∫⁻ x : Pos, ENNReal.ofReal (trkF1_phiA φ a (X i - x)) * (g x) ^ r ∂volume =
      ∫⁻ x : Pos, ∑ i : Fin n,
        ENNReal.ofReal (trkF1_phiA φ a (X i - x)) * (g x) ^ r ∂volume :=
    (trkF3_lintegral_finset_sum Finset.univ _ (fun i _ => hmeas i)).symm
  -- Identify the sum inside the integral with `ofReal (cloudDensity x) * g^r`.
  have hpt : ∀ x : Pos, ∑ i : Fin n,
        ENNReal.ofReal (trkF1_phiA φ a (X i - x)) * (g x) ^ r =
      ENNReal.ofReal N * (ENNReal.ofReal (trkF3_cloudDensity φ a N X x) * (g x) ^ r) := by
    intro x
    have hsum_even : ∑ i : Fin n, trkF1_phiA φ a (X i - x) =
        ∑ i : Fin n, trkF1_phiA φ a (x - X i) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [show X i - x = -(x - X i) by abel, hneg_phi (x - X i)]
    have hnonneg : ∀ i : Fin n, 0 ≤ trkF1_phiA φ a (x - X i) :=
      fun i => trkA1_phiA_nonneg hφ1 ha _
    have hsum_ofReal : ∑ i : Fin n, ENNReal.ofReal (trkF1_phiA φ a (X i - x)) =
        ENNReal.ofReal (∑ i : Fin n, trkF1_phiA φ a (x - X i)) := by
      rw [← hsum_even]
      exact (ENNReal.ofReal_sum_of_nonneg (fun i _ => by
        rw [show X i - x = -(x - X i) by abel, hneg_phi (x - X i)]
        exact hnonneg i)).symm
    have hcloud : ENNReal.ofReal (trkF3_cloudDensity φ a N X x) =
        (N : ℝ≥0∞)⁻¹ * ENNReal.ofReal (∑ i : Fin n, trkF1_phiA φ a (x - X i)) := by
      unfold trkF3_cloudDensity
      rw [ENNReal.ofReal_mul (inv_pos.mpr hNpos).le, ENNReal.ofReal_inv_of_pos hNpos,
        ENNReal.ofReal_natCast]
    calc ∑ i : Fin n, ENNReal.ofReal (trkF1_phiA φ a (X i - x)) * (g x) ^ r
        = (∑ i : Fin n, ENNReal.ofReal (trkF1_phiA φ a (X i - x))) * (g x) ^ r := by
          rw [Finset.sum_mul]
      _ = ENNReal.ofReal (∑ i : Fin n, trkF1_phiA φ a (x - X i)) * (g x) ^ r := by
          rw [hsum_ofReal]
      _ = ENNReal.ofReal N * ((N : ℝ≥0∞)⁻¹ *
            ENNReal.ofReal (∑ i : Fin n, trkF1_phiA φ a (x - X i))) * (g x) ^ r := by
          have hNcast : ENNReal.ofReal (N : ℝ) = (N : ℝ≥0∞) := ENNReal.ofReal_natCast N
          rw [hNcast, ENNReal.mul_inv_cancel_left (b := ENNReal.ofReal (∑ i : Fin n,
            trkF1_phiA φ a (x - X i))) hNne0 hNneTop]
      _ = ENNReal.ofReal N * (ENNReal.ofReal (trkF3_cloudDensity φ a N X x) * (g x) ^ r) := by
          rw [hcloud, mul_assoc]
  have hNmul : (N : ℝ≥0∞)⁻¹ * ∫⁻ x : Pos, ∑ i : Fin n,
        ENNReal.ofReal (trkF1_phiA φ a (X i - x)) * (g x) ^ r ∂volume =
      ∫⁻ x : Pos, ENNReal.ofReal (trkF3_cloudDensity φ a N X x) * (g x) ^ r ∂volume := by
    have hcongr : (fun x : Pos => ∑ i : Fin n,
        ENNReal.ofReal (trkF1_phiA φ a (X i - x)) * (g x) ^ r) =
        fun x => ENNReal.ofReal N * (ENNReal.ofReal (trkF3_cloudDensity φ a N X x) * (g x) ^ r) :=
      funext hpt
    rw [hcongr]
    have hmeasC : AEMeasurable (fun x : Pos =>
        ENNReal.ofReal (trkF3_cloudDensity φ a N X x) * (g x) ^ r) volume := by
      have hcont : Continuous (fun x : Pos => trkF3_cloudDensity φ a N X x) := by
        unfold trkF3_cloudDensity
        have hc : Continuous (fun x : Pos => ∑ i : Fin n, trkF1_phiA φ a (x - X i)) := by
          refine continuous_finsetSum _ fun i _ => ?_
          exact (trkA1_phiA_continuous hφ1 a).comp (continuous_id.sub continuous_const)
        exact continuous_const.mul hc
      exact (ENNReal.continuous_ofReal.comp hcont).aemeasurable.mul (hg.pow_const r)
    rw [lintegral_const_mul'' (ENNReal.ofReal N) hmeasC]
    rw [show ENNReal.ofReal (N : ℝ) = (N : ℝ≥0∞) from ENNReal.ofReal_natCast N]
    exact ENNReal.inv_mul_cancel_left hNne0 hNneTop
  -- Bound by `B ∫ g^r`.
  have hbound_int : ∫⁻ x : Pos, ENNReal.ofReal (trkF3_cloudDensity φ a N X x) * (g x) ^ r ∂volume ≤
      ∫⁻ x : Pos, ENNReal.ofReal B * (g x) ^ r ∂volume := by
    refine lintegral_mono fun x => ?_
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (hM x)) _
  have hconst : ∫⁻ x : Pos, ENNReal.ofReal B * (g x) ^ r ∂volume =
      ENNReal.ofReal B * ∫⁻ x : Pos, (g x) ^ r ∂volume :=
    lintegral_const_mul'' (ENNReal.ofReal B) (hg.pow_const r)
  calc (N : ℝ≥0∞)⁻¹ * ∑ i : Fin n,
        (∫⁻ x : Pos, ENNReal.ofReal (trkF1_phiA φ a (X i - x)) * g x ∂volume) ^ r
      ≤ (N : ℝ≥0∞)⁻¹ * ∑ i : Fin n,
          ∫⁻ x : Pos, ENNReal.ofReal (trkF1_phiA φ a (X i - x)) * (g x) ^ r ∂volume :=
        mul_le_mul_right hsumJ (N : ℝ≥0∞)⁻¹
    _ = (N : ℝ≥0∞)⁻¹ * ∫⁻ x : Pos, ∑ i : Fin n,
          ENNReal.ofReal (trkF1_phiA φ a (X i - x)) * (g x) ^ r ∂volume := by rw [hswap]
    _ = ∫⁻ x : Pos, ENNReal.ofReal (trkF3_cloudDensity φ a N X x) * (g x) ^ r ∂volume :=
        hNmul
    _ ≤ ∫⁻ x : Pos, ENNReal.ofReal B * (g x) ^ r ∂volume := hbound_int
    _ = ENNReal.ofReal B * ∫⁻ x : Pos, (g x) ^ r ∂volume := hconst

end VPFPChaos.Tracking.F3
