module

public import RieszChaos.ProofsB.SoftReverse.SdxRow
public import Mathlib.Topology.Algebra.Order.Floor

/-! # Picard iteration for the row and column bounds of `kpC` (prefix `sdx_`) -/

set_option linter.unusedSectionVars false

@[expose] public section

open MeasureTheory Set Filter Topology

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB.M6

variable {μ : Measure Phase} [IsProbabilityMeasure μ] {Kx : ℝ → Phase → Phase → ℝ}
variable {Tx : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)}

/-- The iterate `E n τ = exp(Kτ) - 1 + B (Kτ)^n / n!`. -/
noncomputable def sdxE (K B : ℝ) (n : ℕ) (τ : ℝ) : ℝ :=
  Real.exp (K * τ) - 1 + B * (K * τ) ^ n / (n.factorial : ℝ)

/-- Antiderivative identity: `K ∫_0^τ E_n = E_{n+1}(τ) - Kτ`. -/
lemma sdx_iter_identity (K B : ℝ) (n : ℕ) (τ : ℝ) :
    K * ∫ σ in (0 : ℝ)..τ, sdxE K B n σ = sdxE K B (n + 1) τ - K * τ := by
  have hA : ∀ σ ∈ uIcc (0 : ℝ) τ, HasDerivAt
      (fun σ : ℝ => Real.exp (K * σ) - K * σ + B * (K * σ) ^ (n + 1) / ((n + 1).factorial : ℝ))
      (K * sdxE K B n σ) σ := by
    intro σ _
    have h1 : HasDerivAt (fun σ : ℝ => K * σ) K σ := by
      simpa using (hasDerivAt_id σ).const_mul K
    have h2 : HasDerivAt (fun σ : ℝ => Real.exp (K * σ)) (Real.exp (K * σ) * K) σ := by
      simpa using h1.exp
    have h3 : HasDerivAt (fun σ : ℝ => (K * σ) ^ (n + 1))
        (((n + 1 : ℕ) : ℝ) * (K * σ) ^ n * K) σ := by
      have := (hasDerivAt_pow (n + 1) (K * σ)).comp σ h1
      exact this.congr_deriv (by simp)
    have h4 := ((h2.sub h1).add ((h3.const_mul B).div_const ((n + 1).factorial : ℝ)))
    convert h4 using 1
    unfold sdxE
    rw [Nat.factorial_succ]
    push_cast
    have hf : ((n.factorial : ℕ) : ℝ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
    field_simp
  have hint : IntervalIntegrable (fun σ => K * sdxE K B n σ) volume 0 τ := by
    unfold sdxE
    apply Continuous.intervalIntegrable
    fun_prop
  have key := intervalIntegral.integral_eq_sub_of_hasDerivAt hA hint
  rw [← intervalIntegral.integral_const_mul, key]
  unfold sdxE
  simp
  ring

/-- `e^x - 1 ≤ x e^x` for real `x`. -/
lemma sdx_exp_sub_one_le (x : ℝ) : Real.exp x - 1 ≤ x * Real.exp x := by
  have h := Real.add_one_le_exp (-x)
  have hpos := Real.exp_pos x
  have h2 : Real.exp x * (1 - x) ≤ Real.exp x * Real.exp (-x) :=
    mul_le_mul_of_nonneg_left (by linarith) hpos.le
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h2
  nlinarith

/-- The exponential bound used at the end: `e^{Kτ} - 1 ≤ K τ e^{K}` for `0 ≤ K`, `0 ≤ τ ≤ 1`. -/
lemma sdx_expo_le {K τ : ℝ} (hK : 0 ≤ K) (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1) :
    Real.exp (K * τ) - 1 ≤ K * τ * Real.exp K := by
  have h1 := sdx_exp_sub_one_le (K * τ)
  have h2 : Real.exp (K * τ) ≤ Real.exp K :=
    Real.exp_le_exp.2 (by nlinarith)
  have h3 : 0 ≤ K * τ := mul_nonneg hK hτ
  nlinarith [Real.exp_pos (K * τ)]

/-- `|∫_a^b f| ≤ ∫_{uIoc a b} |f|` for any order of the endpoints. -/
lemma sdx_abs_int_le (a b : ℝ) (f : ℝ → ℝ) :
    |∫ r in a..b, f r| ≤ ∫ r in uIoc a b, |f r| := by
  rcases le_total a b with h | h
  · rw [uIoc_of_le h, ← intervalIntegral.integral_of_le h]
    exact intervalIntegral.abs_integral_le_integral_abs h
  · rw [uIoc_of_ge h, ← intervalIntegral.integral_of_le h, intervalIntegral.integral_symm b a,
      abs_neg]
    exact intervalIntegral.abs_integral_le_integral_abs h

/-- Change of variables `r ↦ |r - s|` on `uIoc s t`. -/
lemma sdx_uIoc_change (s t : ℝ) (g : ℝ → ℝ) :
    ∫ r : ℝ in uIoc s t, g |r - s| = ∫ σ in (0 : ℝ)..|t - s|, g σ := by
  rcases le_total s t with h | h
  · rw [uIoc_of_le h, ← intervalIntegral.integral_of_le h]
    have e : ∫ r in s..t, g |r - s| = ∫ r in s..t, g (r - s) := by
      apply intervalIntegral.integral_congr
      intro r hr
      rw [uIcc_of_le h] at hr
      simp only
      rw [abs_of_nonneg (by linarith [hr.1])]
    rw [e, intervalIntegral.integral_comp_sub_right g s, sub_self,
      abs_of_nonneg (sub_nonneg.2 h)]
  · rw [uIoc_of_ge h, ← intervalIntegral.integral_of_le h]
    have e : ∫ r in t..s, g |r - s| = ∫ r in t..s, g (s - r) := by
      apply intervalIntegral.integral_congr
      intro r hr
      rw [uIcc_of_le h] at hr
      simp only
      rw [abs_of_nonpos (by linarith [hr.2]), neg_sub]
    rw [e, intervalIntegral.integral_comp_sub_left g s, sub_self, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.2 h)]

/-- Integrability on `(volume.restrict (uIoc a b)).prod μ` of a jointly continuous bounded family. -/
lemma sdx_int_uIoc {F : ℝ → Phase → ℝ} (hF : Continuous (fun q : ℝ × Phase => F q.1 q.2))
    {a b MG : ℝ} (hbd : ∀ r ∈ uIcc a b, ∀ z', |F r z'| ≤ MG) :
    Integrable (fun p : ℝ × Phase => F p.1 p.2) ((volume.restrict (uIoc a b)).prod μ) := by
  have hfin : IsFiniteMeasure (volume.restrict (uIoc a b)) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ, Real.volume_uIoc]
    exact ENNReal.ofReal_lt_top
  have hS : (volume.restrict (uIoc a b)).prod μ
      = (volume.prod μ).restrict (uIoc a b ×ˢ (univ : Set Phase)) := by
    conv_lhs => rw [← Measure.restrict_univ (μ := μ)]
    rw [Measure.prod_restrict]
  refine Integrable.mono' (integrable_const MG) hF.aestronglyMeasurable ?_
  rw [hS]
  refine (ae_restrict_mem (measurableSet_uIoc.prod MeasurableSet.univ)).mono ?_
  rintro p hp
  rw [Real.norm_eq_abs]
  exact hbd p.1 (uIoc_subset_uIcc hp.1) p.2

/-- Integrability on `μ.prod μ` of a jointly continuous family bounded by `C`. -/
lemma sdx_int_prod {f : Phase → Phase → ℝ} (hf : Continuous (fun p : Phase × Phase => f p.1 p.2))
    {C : ℝ} (hC : ∀ a b, |f a b| ≤ C) :
    Integrable (fun p : Phase × Phase => f p.1 p.2) (μ.prod μ) :=
  Integrable.of_bound hf.aestronglyMeasurable C
    (ae_of_all _ fun p => by rw [Real.norm_eq_abs]; exact hC _ _)

/-- Nonnegativity of the iterates. -/
lemma sdxE_nonneg {K B τ : ℝ} (n : ℕ) (hK : 0 ≤ K) (hB : 0 ≤ B) (hτ : 0 ≤ τ) :
    0 ≤ sdxE K B n τ := by
  unfold sdxE
  have h1 : 0 ≤ K * τ := mul_nonneg hK hτ
  have h2 := Real.one_le_exp h1
  have h3 : 0 ≤ B * (K * τ) ^ n / (n.factorial : ℝ) :=
    div_nonneg (mul_nonneg hB (pow_nonneg h1 n)) (Nat.cast_nonneg _)
  linarith

/-- One Picard step: the `z'`-integral of the row integrand `|Kx + ∫ Kx kpC|`, given the row bound on `Kx`
and the iterate bound `E` for the row of `kpC r s`. -/
lemma sdx_row_step (hK : WKernel μ Kx) {M : ℝ} (hTc : Continuous Tx) (hM : ∀ r, ‖Tx r‖ ≤ M)
    {K : ℝ} (hK0 : 0 ≤ K) (hrow : ∀ r z, ∫ w, |Kx r z w| ∂μ ≤ K) (r s : ℝ) (z : Phase)
    {B E : ℝ} (hB : ∀ w z', |kpC hK Tx r s w z'| ≤ B) (hE : 0 ≤ E)
    (hIH : ∀ w, ∫ z', |kpC hK Tx r s w z'| ∂μ ≤ E) :
    ∫ z', |Kx r z z' + ∫ w, Kx r z w * kpC hK Tx r s w z' ∂μ| ∂μ ≤ K + K * E := by
  obtain ⟨CK, hCK0, hCK⟩ := hK.bd
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 0)
  have hKc : Continuous (fun w : Phase => Kx r z w) := sdx_Kz_cont hK r z
  have hKc2 : Continuous (fun p : Phase × Phase => kpC hK Tx r s p.1 p.2) :=
    (kpC_continuous hK hTc hM).comp (f := fun p : Phase × Phase => (r, s, p.1, p.2))
      (by fun_prop)
  have hKabs : Integrable (fun w : Phase => |Kx r z w|) μ :=
    Integrable.of_bound hKc.abs.aestronglyMeasurable CK
      (ae_of_all _ fun w => by rw [Real.norm_eq_abs, abs_abs]; exact hCK r z w)
  have hF : Integrable (fun p : Phase × Phase => |Kx r z p.2| * |kpC hK Tx r s p.2 p.1|) (μ.prod μ) :=
    sdx_int_prod (f := fun a b => |Kx r z b| * |kpC hK Tx r s b a|)
      (((hKc.comp continuous_snd).abs).mul ((hKc2.comp continuous_swap).abs)) (C := CK * B)
      (fun a b => by
        rw [abs_mul, abs_abs, abs_abs]
        exact mul_le_mul (hCK r z b) (hB b a) (abs_nonneg _) hCK0)
  have hJle : ∀ z', |∫ w, Kx r z w * kpC hK Tx r s w z' ∂μ|
      ≤ ∫ w, |Kx r z w| * |kpC hK Tx r s w z'| ∂μ := fun z' => by
    have := norm_integral_le_integral_norm (μ := μ) (fun w => Kx r z w * kpC hK Tx r s w z')
    simpa [Real.norm_eq_abs, abs_mul] using this
  have hJint : Integrable (fun z' : Phase => |∫ w, Kx r z w * kpC hK Tx r s w z' ∂μ|) μ :=
    Integrable.of_bound (sdx_J_cont hK hTc hM r s z).abs.aestronglyMeasurable (CK * B)
      (ae_of_all _ fun z' => by
        rw [Real.norm_eq_abs, abs_abs]
        exact sdx_J_bound hK r s z z' (hCK r z) (fun w => hB w z'))
  have h1 : ∫ z', |∫ w, Kx r z w * kpC hK Tx r s w z' ∂μ| ∂μ
      ≤ ∫ z', ∫ w, |Kx r z w| * |kpC hK Tx r s w z'| ∂μ ∂μ :=
    integral_mono_of_nonneg (ae_of_all _ fun z' => abs_nonneg _) hF.integral_prod_left
      (ae_of_all _ hJle)
  have hswap : ∫ z', ∫ w, |Kx r z w| * |kpC hK Tx r s w z'| ∂μ ∂μ
      = ∫ w, ∫ z', |Kx r z w| * |kpC hK Tx r s w z'| ∂μ ∂μ :=
    integral_integral_swap (f := fun z' w => |Kx r z w| * |kpC hK Tx r s w z'|) hF
  have h2 : ∫ w, ∫ z', |Kx r z w| * |kpC hK Tx r s w z'| ∂μ ∂μ ≤ ∫ w, |Kx r z w| * E ∂μ :=
    integral_mono_of_nonneg (ae_of_all _ fun w => integral_nonneg fun z' =>
      mul_nonneg (abs_nonneg _) (abs_nonneg _))
      (hKabs.mul_const E)
      (ae_of_all _ fun w => by
        dsimp only
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left (hIH w) (abs_nonneg _))
  have h3 : ∫ w, |Kx r z w| * E ∂μ = (∫ w, |Kx r z w| ∂μ) * E := integral_mul_const E _
  have h4 : (∫ w, |Kx r z w| ∂μ) * E ≤ K * E := mul_le_mul_of_nonneg_right (hrow r z) hE
  have h5 : ∫ z', |Kx r z z' + ∫ w, Kx r z w * kpC hK Tx r s w z' ∂μ| ∂μ
      ≤ ∫ z', (|Kx r z z'| + |∫ w, Kx r z w * kpC hK Tx r s w z' ∂μ|) ∂μ :=
    integral_mono_of_nonneg (ae_of_all _ fun z' => abs_nonneg _) (hKabs.add hJint)
      (ae_of_all _ fun z' => abs_add_le _ _)
  rw [integral_add hKabs hJint] at h5
  have hrz := hrow r z
  linarith

/-- Picard iterate bound on the box `[-R,R]`, with the uniform bound `B` on `kpC`. -/
lemma sdx_row_iter [μ.IsOpenPosMeasure] (hK : WKernel μ Kx) {M : ℝ} (hTc : Continuous Tx)
    (hM : ∀ r, ‖Tx r‖ ≤ M) (hR : ∀ r, RepresentsIntegralOperator (Kx r) (Tx r))
    {K : ℝ} (hK0 : 0 ≤ K) (hrow : ∀ r z, ∫ w, |Kx r z w| ∂μ ≤ K)
    {R B : ℝ} (hR0 : 0 ≤ R) (hB0 : 0 ≤ B)
    (hB : ∀ t ∈ Icc (-R) R, ∀ s ∈ Icc (-R) R, ∀ z z', |kpC hK Tx t s z z'| ≤ B) (n : ℕ) :
    ∀ t ∈ Icc (-R) R, ∀ s ∈ Icc (-R) R, ∀ z : Phase,
      ∫ z', |kpC hK Tx t s z z'| ∂μ ≤ sdxE K B n |t - s| := by
  induction n with
  | zero =>
    intro t ht s hs z
    have hb : ∫ z', |kpC hK Tx t s z z'| ∂μ ≤ B := by
      have := norm_integral_le_of_norm_le_const (μ := μ) (f := fun z' => |kpC hK Tx t s z z'|)
        (C := B) (ae_of_all _ fun z' => by rw [Real.norm_eq_abs, abs_abs]; exact hB t ht s hs z z')
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => abs_nonneg _)] at this
      simpa using this
    have h1 := Real.one_le_exp (mul_nonneg hK0 (abs_nonneg (t - s)))
    unfold sdxE
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
    linarith
  | succ n ih =>
    intro t ht s hs z
    obtain ⟨MG, hMG0, hMG⟩ := sdx_G_bound hK hTc hM hR0 hs ht
    have hGc : Continuous (fun q : ℝ × Phase =>
        |Kx q.1 z q.2 + ∫ w, Kx q.1 z w * kpC hK Tx q.1 s w q.2 ∂μ|) :=
      (sdx_G_cont hK hTc hM z s).abs
    have hGint : Integrable (fun p : ℝ × Phase =>
        |Kx p.1 z p.2 + ∫ w, Kx p.1 z w * kpC hK Tx p.1 s w p.2 ∂μ|)
        ((volume.restrict (uIoc s t)).prod μ) :=
      sdx_int_uIoc hGc (a := s) (b := t) (MG := MG)
        (fun r hr z' => by rw [abs_abs]; exact hMG r hr z z')
    -- step 1: pointwise Volterra and the interval bound
    have hs1 : ∫ z', |kpC hK Tx t s z z'| ∂μ
        ≤ ∫ z', (∫ r : ℝ in uIoc s t, |Kx r z z' + ∫ w, Kx r z w * kpC hK Tx r s w z' ∂μ| ∂volume) ∂μ :=
      integral_mono_of_nonneg (ae_of_all _ fun z' => abs_nonneg _) hGint.integral_prod_right
        (ae_of_all _ fun z' => by
          dsimp only
          rw [sdx_volterra_left hK hTc hM hR t s z z', abs_neg]
          exact sdx_abs_int_le s t _)
    -- step 2: swap
    have hs2 : ∫ z', (∫ r : ℝ in uIoc s t, |Kx r z z' + ∫ w, Kx r z w * kpC hK Tx r s w z' ∂μ| ∂volume) ∂μ
        = ∫ r : ℝ in uIoc s t, (∫ z', |Kx r z z' + ∫ w, Kx r z w * kpC hK Tx r s w z' ∂μ| ∂μ) ∂volume :=
      integral_integral_swap (f := fun z' (r : ℝ) =>
        |Kx r z z' + ∫ w, Kx r z w * kpC hK Tx r s w z' ∂μ|) hGint.swap
    -- step 3: pointwise row bound
    have hs3 : ∫ r : ℝ in uIoc s t, (∫ z', |Kx r z z' + ∫ w, Kx r z w * kpC hK Tx r s w z' ∂μ| ∂μ) ∂volume
        ≤ ∫ r : ℝ in uIoc s t, (K + K * sdxE K B n |r - s|) ∂volume := by
      have hc : Continuous (fun r : ℝ => K + K * sdxE K B n |r - s|) := by
        unfold sdxE; fun_prop
      refine setIntegral_mono_on hGint.integral_prod_left hc.integrableOn_uIoc
        measurableSet_uIoc ?_
      · intro r hr
        have hrR : r ∈ Icc (-R) R := uIcc_subset_Icc hs ht (uIoc_subset_uIcc hr)
        exact sdx_row_step hK hTc hM hK0 hrow r s z (fun w z' => hB r hrR s hs w z')
          (sdxE_nonneg n hK0 hB0 (abs_nonneg _))
          (fun w => ih r hrR s hs w)
    -- step 4: evaluate the interval integral
    have hs4 : ∫ r : ℝ in uIoc s t, (K + K * sdxE K B n |r - s|) ∂volume
        = sdxE K B (n + 1) |t - s| := by
      have hc : Continuous (fun r : ℝ => sdxE K B n |r - s|) := by
        unfold sdxE; fun_prop
      have hI1 : IntegrableOn (fun _ : ℝ => K) (uIoc s t) volume :=
        continuous_const.integrableOn_uIoc
      have hI2 : IntegrableOn (fun r : ℝ => K * sdxE K B n |r - s|) (uIoc s t) volume :=
        (continuous_const.mul hc).integrableOn_uIoc
      have hlen : volume.real (uIoc s t) = |t - s| := by
        simp only [Measure.real, Real.volume_uIoc, ENNReal.toReal_ofReal (abs_nonneg _)]
      rw [integral_add hI1 hI2, integral_const_mul, setIntegral_const,
        sdx_uIoc_change s t (sdxE K B n), hlen, smul_eq_mul, sdx_iter_identity]
      ring
    calc ∫ z', |kpC hK Tx t s z z'| ∂μ
        ≤ _ := hs1
      _ = _ := hs2
      _ ≤ _ := hs3
      _ = sdxE K B (n + 1) |t - s| := hs4

/-- **Row bound for `kpC`.** If every row of `Kx` has `∫ |Kx r z ·| ≤ K`, then for `|t-s| ≤ 1` in a box,
`∫ z' |kpC t s z z'| ≤ K exp(2K) |t-s|`. The constant depends only on `K`. -/
theorem sdx_row_bound [μ.IsOpenPosMeasure] (hK : WKernel μ Kx) {M : ℝ} (hTc : Continuous Tx)
    (hM : ∀ r, ‖Tx r‖ ≤ M) (hR : ∀ r, RepresentsIntegralOperator (Kx r) (Tx r))
    {K : ℝ} (hK0 : 0 ≤ K) (hrow : ∀ r z, ∫ w, |Kx r z w| ∂μ ≤ K)
    {R : ℝ} (hR0 : 0 ≤ R) {t s : ℝ} (ht : t ∈ Icc (-R) R) (hs : s ∈ Icc (-R) R)
    (hts : |t - s| ≤ 1) (z : Phase) :
    ∫ z', |kpC hK Tx t s z z'| ∂μ ≤ K * Real.exp (2 * K) * |t - s| := by
  obtain ⟨B, hB0, hB⟩ := kp10_kpC_bdd_R hK hTc hM hR0
  have hn := sdx_row_iter hK hTc hM hR hK0 hrow hR0 hB0 (fun t ht s hs z z' => hB t ht s hs z z')
  have hτ : 0 ≤ |t - s| := abs_nonneg _
  have hv : Tendsto (fun n : ℕ => sdxE K B n |t - s|) atTop
      (𝓝 (Real.exp (K * |t - s|) - 1 + B * 0)) := by
    unfold sdxE
    simp only [mul_div_assoc]
    exact tendsto_const_nhds.add ((FloorSemiring.tendsto_pow_div_factorial_atTop (K * |t - s|)).const_mul B)
  have hlim : ∫ z', |kpC hK Tx t s z z'| ∂μ ≤ Real.exp (K * |t - s|) - 1 + B * 0 :=
    ge_of_tendsto hv (Eventually.of_forall fun n => hn n t ht s hs z)
  rw [mul_zero, add_zero] at hlim
  have hexp := sdx_expo_le hK0 hτ hts
  have hK2 : Real.exp K ≤ Real.exp (2 * K) := Real.exp_le_exp.2 (by linarith)
  have h3 := mul_le_mul_of_nonneg_left hK2 (mul_nonneg hK0 hτ)
  calc ∫ z', |kpC hK Tx t s z z'| ∂μ ≤ Real.exp (K * |t - s|) - 1 := hlim
    _ ≤ K * |t - s| * Real.exp K := hexp
    _ ≤ K * |t - s| * Real.exp (2 * K) := h3
    _ = K * Real.exp (2 * K) * |t - s| := by ring

end RieszChaos.ProofsB
