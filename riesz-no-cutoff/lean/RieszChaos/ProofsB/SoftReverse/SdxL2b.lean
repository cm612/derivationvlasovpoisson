module

public import RieszChaos.ProofsB.SoftReverse.SdxInc
public import RieszChaos.ProofsB.SoftReverse.SdxL2
public import RieszChaos.ProofsB.ECM1GradDeriv

/-! # Gradient increment bound in `L²(μ⊗μ)` for the two-point kernel (prefix `sdx_`, item (D))

Differentiate the four terms of `sdx_increment` in the first mark, then apply the weighted Schur bound
`sdx_schur_L2` to each and Minkowski's inequality in `L²(μ⊗μ)`. -/

set_option linter.unusedSectionVars false

@[expose] public section

open MeasureTheory Set

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB.M6

variable {μ : Measure Phase} [IsProbabilityMeasure μ]

/-- Bounded measurable kernels. -/
def sdx_BM (f : Phase → Phase → ℝ) : Prop :=
  Measurable (fun p : Phase × Phase => f p.1 p.2) ∧ ∃ B : ℝ, ∀ z z', |f z z'| ≤ B

/-- The `L²(μ⊗μ)` norm of a kernel, as an iterated integral. -/
noncomputable def sdx_N2 (μ : Measure Phase) (f : Phase → Phase → ℝ) : ℝ :=
  Real.sqrt (∫ z, ∫ z', (f z z') ^ 2 ∂μ ∂μ)

lemma sdx_BM_add {f g : Phase → Phase → ℝ} (hf : sdx_BM f) (hg : sdx_BM g) :
    sdx_BM (fun z z' => f z z' + g z z') := by
  obtain ⟨hfm, B, hB⟩ := hf
  obtain ⟨hgm, C, hC⟩ := hg
  exact ⟨hfm.add hgm, B + C, fun z z' => (abs_add_le _ _).trans (add_le_add (hB z z') (hC z z'))⟩

lemma sdx_BM_swap {f : Phase → Phase → ℝ} (hf : sdx_BM f) : sdx_BM (fun z z' => f z' z) := by
  obtain ⟨hfm, B, hB⟩ := hf
  exact ⟨hfm.comp measurable_swap, B, fun z z' => hB z' z⟩

lemma sdx_BM_abs {f : Phase → Phase → ℝ} (hf : sdx_BM f) : sdx_BM (fun z z' => |f z z'|) := by
  obtain ⟨hfm, B, hB⟩ := hf
  exact ⟨continuous_abs.measurable.comp hfm, B, fun z z' => by rw [abs_abs]; exact hB z z'⟩

/-- Composition `∫ f z w * g w z' dμ(w)` of bounded measurable kernels. -/
lemma sdx_BM_comp {f g : Phase → Phase → ℝ} (hf : sdx_BM f) (hg : sdx_BM g) :
    sdx_BM (fun z z' => ∫ w, f z w * g w z' ∂μ) := by
  obtain ⟨hfm, B, hB⟩ := hf
  obtain ⟨hgm, C, hC⟩ := hg
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 0)
  refine ⟨?_, B * C, fun z z' => sdg_int_const_bound (fun w => ?_)⟩
  · exact sdx_meas_int (f := fun (q : Phase × Phase) (w : Phase) => f q.1 w * g w q.2)
      ((hfm.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
        (hgm.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))))
  · rw [abs_mul]
    exact mul_le_mul (hB z w) (hC w z') (abs_nonneg _) hB0

lemma sdx_BM_sq_int {f : Phase → Phase → ℝ} (hf : sdx_BM f) :
    Integrable (fun p : Phase × Phase => (f p.1 p.2) ^ 2) (μ.prod μ) := by
  obtain ⟨hfm, B, hB⟩ := hf
  exact sdx_bdd_int2 (hfm.pow_const 2) (D := B ^ 2) (fun p => by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hB _ _) 2)

lemma sdx_N2_prod {f : Phase → Phase → ℝ} (hf : sdx_BM f) :
    sdx_N2 μ f = Real.sqrt (∫ p : Phase × Phase, (f p.1 p.2) ^ 2 ∂(μ.prod μ)) := by
  unfold sdx_N2
  rw [integral_prod _ (sdx_BM_sq_int hf)]

lemma sdx_N2_nonneg (f : Phase → Phase → ℝ) : 0 ≤ sdx_N2 μ f := Real.sqrt_nonneg _

lemma sdx_N2_mono {f g : Phase → Phase → ℝ} (hf : sdx_BM f) (hg : sdx_BM g)
    (h0 : ∀ z z', 0 ≤ f z z') (h : ∀ z z', f z z' ≤ g z z') : sdx_N2 μ f ≤ sdx_N2 μ g := by
  rw [sdx_N2_prod hf, sdx_N2_prod hg]
  exact Real.sqrt_le_sqrt (integral_mono (sdx_BM_sq_int hf) (sdx_BM_sq_int hg)
    fun p => pow_le_pow_left₀ (h0 _ _) (h _ _) 2)

/-- Minkowski's inequality for bounded measurable kernels. -/
lemma sdx_N2_add {f g : Phase → Phase → ℝ} (hf : sdx_BM f) (hg : sdx_BM g) :
    sdx_N2 μ (fun z z' => f z z' + g z z') ≤ sdx_N2 μ f + sdx_N2 μ g := by
  rw [sdx_N2_prod (sdx_BM_add hf hg), sdx_N2_prod hf, sdx_N2_prod hg]
  have hF := sdx_BM_sq_int (μ := μ) hf
  have hG := sdx_BM_sq_int (μ := μ) hg
  have hFG : Integrable (fun p : Phase × Phase => f p.1 p.2 * g p.1 p.2) (μ.prod μ) := by
    obtain ⟨hfm, B, hB⟩ := hf
    obtain ⟨hgm, C, hC⟩ := hg
    exact sdx_bdd_int2 (hfm.mul hgm) (D := B * C) (fun p => by
      rw [abs_mul]
      exact mul_le_mul (hB _ _) (hC _ _) (abs_nonneg _) ((abs_nonneg _).trans (hB p.1 p.2)))
  set Q := ∫ p : Phase × Phase, (f p.1 p.2) ^ 2 ∂(μ.prod μ) with hQ
  set m := ∫ p : Phase × Phase, (g p.1 p.2) ^ 2 ∂(μ.prod μ) with hm
  set S := ∫ p : Phase × Phase, f p.1 p.2 * g p.1 p.2 ∂(μ.prod μ) with hS
  have hQ0 : 0 ≤ Q := integral_nonneg fun _ => sq_nonneg _
  have hm0 : 0 ≤ m := integral_nonneg fun _ => sq_nonneg _
  have hquad : ∀ x : ℝ, 0 ≤ Q - 2 * x * S + x ^ 2 * m := by
    intro x
    have e : ∫ p : Phase × Phase, (f p.1 p.2 - x * g p.1 p.2) ^ 2 ∂(μ.prod μ)
        = Q - 2 * x * S + x ^ 2 * m := by
      have h1 : ∀ p : Phase × Phase, (f p.1 p.2 - x * g p.1 p.2) ^ 2
          = ((f p.1 p.2) ^ 2 - 2 * x * (f p.1 p.2 * g p.1 p.2)) + x ^ 2 * (g p.1 p.2) ^ 2 :=
        fun p => by ring
      simp_rw [h1]
      have i1 : Integrable (fun p : Phase × Phase =>
          (f p.1 p.2) ^ 2 - 2 * x * (f p.1 p.2 * g p.1 p.2)) (μ.prod μ) :=
        hF.sub (hFG.const_mul (2 * x))
      rw [integral_add i1 (hG.const_mul (x ^ 2)), integral_sub hF (hFG.const_mul (2 * x)),
        integral_const_mul (2 * x), integral_const_mul (x ^ 2)]
    rw [← e]
    exact integral_nonneg fun _ => sq_nonneg _
  have hcs : S ^ 2 ≤ m * Q := sdg_disc m S Q hquad
  have hsum : ∫ p : Phase × Phase, (f p.1 p.2 + g p.1 p.2) ^ 2 ∂(μ.prod μ) = Q + 2 * S + m := by
    have h1 : ∀ p : Phase × Phase, (f p.1 p.2 + g p.1 p.2) ^ 2
        = ((f p.1 p.2) ^ 2 + 2 * (f p.1 p.2 * g p.1 p.2)) + (g p.1 p.2) ^ 2 := fun p => by ring
    simp_rw [h1]
    have i1 : Integrable (fun p : Phase × Phase =>
        (f p.1 p.2) ^ 2 + 2 * (f p.1 p.2 * g p.1 p.2)) (μ.prod μ) := hF.add (hFG.const_mul 2)
    rw [integral_add i1 hG, integral_add hF (hFG.const_mul 2), integral_const_mul 2]
  rw [hsum]
  have hsQ := Real.sq_sqrt hQ0
  have hsm := Real.sq_sqrt hm0
  have hSle : S ≤ Real.sqrt Q * Real.sqrt m := by
    rw [← Real.sqrt_mul hQ0, mul_comm Q]
    exact Real.le_sqrt_of_sq_le hcs
  rw [Real.sqrt_le_left (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  nlinarith

/-- Exchange of the two marks in the `L²` norm. -/
lemma sdx_N2_swap {f : Phase → Phase → ℝ} (hf : sdx_BM f) :
    sdx_N2 μ (fun z z' => f z' z) = sdx_N2 μ f := by
  unfold sdx_N2
  congr 1
  exact integral_integral_swap (f := fun z z' => (f z' z) ^ 2) (μ := μ) (ν := μ)
    (sdx_BM_sq_int (sdx_BM_swap hf))

/-- Schur bound, in norm form. -/
lemma sdx_N2_schur {k F : Phase → Phase → ℝ} (hk : sdx_BM k) (hk0 : ∀ w z, 0 ≤ k w z)
    (hF : sdx_BM F) {a₁ a₂ : ℝ} (h₁ : ∀ z, ∫ w, k w z ∂μ ≤ a₁) (h₂ : ∀ w, ∫ z, k w z ∂μ ≤ a₂) :
    sdx_N2 μ (fun z z' => ∫ w, k w z * F w z' ∂μ) ≤ Real.sqrt (a₁ * a₂) * sdx_N2 μ F := by
  obtain ⟨hkm, B, hkB⟩ := hk
  obtain ⟨hFm, C, hFB⟩ := hF
  have ha₁ : 0 ≤ a₁ := (integral_nonneg fun w => hk0 w 0).trans (h₁ 0)
  have ha₂ : 0 ≤ a₂ := (integral_nonneg fun z => hk0 0 z).trans (h₂ 0)
  unfold sdx_N2
  rw [← Real.sqrt_mul (mul_nonneg ha₁ ha₂)]
  exact Real.sqrt_le_sqrt (sdx_schur_L2 hk0 hkm hkB hFm hFB h₁ h₂)

/-- Derivative of a kernel in its first mark. -/
noncomputable def sdx_D1 (F : Phase → Phase → ℝ) (z w : Phase) : Phase →L[ℝ] ℝ := m2_secF F w z

/-- Derivative of a kernel in its second mark. -/
noncomputable def sdx_D2 (F : Phase → Phase → ℝ) (w z : Phase) : Phase →L[ℝ] ℝ := m2_secL F w z

lemma sdx_D1_has {F : Phase → Phase → ℝ} (hF : ContDiff ℝ 1 (fun p : Phase × Phase => F p.1 p.2))
    (z w : Phase) : HasFDerivAt (fun a => F a w) (sdx_D1 F z w) z :=
  m2_hasFDerivAt_fst_slot hF w z

lemma sdx_D2_has {F : Phase → Phase → ℝ} (hF : ContDiff ℝ 1 (fun p : Phase × Phase => F p.1 p.2))
    (w z : Phase) : HasFDerivAt (fun a => F w a) (sdx_D2 F w z) z :=
  m2_hasFDerivAt_snd_slot hF w z

lemma sdx_D1_cont {F : Phase → Phase → ℝ} (hF : ContDiff ℝ 1 (fun p : Phase × Phase => F p.1 p.2)) :
    Continuous (fun p : Phase × Phase => sdx_D1 F p.1 p.2) :=
  (hF.continuous_fderiv one_ne_zero).clm_comp continuous_const

lemma sdx_D2_cont {F : Phase → Phase → ℝ} (hF : ContDiff ℝ 1 (fun p : Phase × Phase => F p.1 p.2)) :
    Continuous (fun p : Phase × Phase => sdx_D2 F p.1 p.2) :=
  (hF.continuous_fderiv one_ne_zero).clm_comp continuous_const

lemma sdx_D_bdd {F : Phase → Phase → ℝ} {D : ℝ}
    (hD : ∀ p : Phase × Phase, ‖fderiv ℝ (fun p : Phase × Phase => F p.1 p.2) p‖ ≤ D) :
    ∃ E : ℝ, 0 ≤ E ∧ (∀ z w, ‖sdx_D1 F z w‖ ≤ E) ∧ ∀ w z, ‖sdx_D2 F w z‖ ≤ E := by
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD 0)
  refine ⟨D * ‖ContinuousLinearMap.inl ℝ Phase Phase‖ + D * ‖ContinuousLinearMap.inr ℝ Phase Phase‖,
    by positivity, fun z w => ?_, fun w z => ?_⟩
  · refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul_of_nonneg_right (hD _) (norm_nonneg _)).trans (le_add_of_nonneg_right ?_))
    positivity
  · refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul_of_nonneg_right (hD _) (norm_nonneg _)).trans (le_add_of_nonneg_left ?_))
    positivity

/-- Differentiation of `a ↦ ∫ G w a * c w dμ(w)` under the integral. -/
lemma sdx_deriv_int {G : Phase → Phase → ℝ} {Gd : Phase → Phase → (Phase →L[ℝ] ℝ)} {c : Phase → ℝ}
    (hGc : Continuous (fun p : Phase × Phase => G p.1 p.2))
    (hGd : Continuous (fun p : Phase × Phase => Gd p.1 p.2))
    (hG : ∀ w a, HasFDerivAt (fun b => G w b) (Gd w a) a) (hc : Continuous c)
    {B E C : ℝ} (hB : ∀ w z, |G w z| ≤ B) (hE : ∀ w z, ‖Gd w z‖ ≤ E) (hC : ∀ w, |c w| ≤ C)
    (z : Phase) :
    HasFDerivAt (fun a => ∫ w, G w a * c w ∂μ) (∫ w, c w • Gd w z ∂μ) z := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have hGa : ∀ a : Phase, Continuous (fun w => G w a) := fun a =>
    hGc.comp (continuous_id.prodMk continuous_const)
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun (a : Phase) (w : Phase) => G w a * c w)
    (F' := fun (a : Phase) (w : Phase) => c w • Gd w a)
    (bound := fun _ => C * E) (s := univ) Filter.univ_mem ?_ ?_ ?_ ?_ (integrable_const _) ?_
  · exact Filter.Eventually.of_forall fun a => ((hGa a).mul hc).aestronglyMeasurable
  · exact sdx_bdd_int ((hGa z).mul hc).measurable (D := B * C) (fun w => by
      rw [abs_mul]
      exact mul_le_mul (hB w z) (hC w) (abs_nonneg _) ((abs_nonneg _).trans (hB w z)))
  · exact (hc.smul (hGd.comp (continuous_id.prodMk continuous_const))).aestronglyMeasurable
  · refine ae_of_all _ fun w a _ => ?_
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (hC w) (hE w a) (norm_nonneg _) hC0
  · exact ae_of_all _ fun w a _ => (hG w a).mul_const (c w)

/-- `‖∫ c w • V w‖ ≤ ∫ ‖V w‖ * f w` when `|c| ≤ f`. -/
lemma sdx_norm_int_le {c f : Phase → ℝ} {V : Phase → (Phase →L[ℝ] ℝ)}
    (hcf : ∀ w, |c w| ≤ f w) (hfm : Measurable f) {C E : ℝ} (hfC : ∀ w, |f w| ≤ C)
    (hVm : Measurable (fun w => ‖V w‖)) (hVE : ∀ w, ‖V w‖ ≤ E) :
    ‖∫ w, c w • V w ∂μ‖ ≤ ∫ w, ‖V w‖ * f w ∂μ := by
  have hi : Integrable (fun w => ‖V w‖ * f w) μ :=
    sdx_bdd_int (hVm.mul hfm) (D := E * C) (fun w => by
      rw [abs_mul, abs_of_nonneg (norm_nonneg _)]
      exact mul_le_mul (hVE w) (hfC w) (abs_nonneg _) ((norm_nonneg _).trans (hVE w)))
  refine norm_integral_le_of_norm_le hi (ae_of_all _ fun w => ?_)
  rw [norm_smul, Real.norm_eq_abs, mul_comm]
  exact mul_le_mul_of_nonneg_left (hcf w) (norm_nonneg _)

attribute [local irreducible] sdx_D1 sdx_D2

set_option maxHeartbeats 400000 in
-- four differentiations under the integral and the assembly
/-- **Gradient increment bound.** `N` is the `L²(μ⊗μ)` norm of the derivative in the first mark. -/
theorem sdx_grad_increment {C' d T : ℝ} {W : ℝ → Phase → Phase → ℝ} [μ.IsOpenPosMeasure]
    (O : SdyOps C' d T μ W) {s t t' : ℝ} (hs : s ∈ softTimeInterval T)
    (ht : t ∈ softTimeInterval T) (ht' : t' ∈ softTimeInterval T)
    (X : Phase → Phase → ℝ) (hXC1 : ContDiff ℝ 1 (fun p : Phase × Phase => X p.1 p.2))
    (hXb : ∃ B : ℝ, ∀ z z', |X z z'| ≤ B)
    (hXD : ∃ D : ℝ, ∀ p : Phase × Phase, ‖fderiv ℝ (fun p : Phase × Phase => X p.1 p.2) p‖ ≤ D)
    (hX : RepresentsIntegralOperator X (O.U t s - 1))
    (hPD : ∃ D : ℝ, ∀ p : Phase × Phase,
      ‖fderiv ℝ (fun p : Phase × Phase => O.P t t' p.1 p.2) p‖ ≤ D)
    {κ a₁ a₂ : ℝ} (hκ1 : ∀ z, ∫ z', |X z z'| ∂μ ≤ κ) (hκ2 : ∀ z', ∫ z, |X z z'| ∂μ ≤ κ)
    (ha1 : ∀ z, ∫ w, ‖fderiv ℝ (fun a => X w a) z‖ ∂μ ≤ a₁)
    (ha2 : ∀ w, ∫ z, ‖fderiv ℝ (fun a => X w a) z‖ ∂μ ≤ a₂) :
    Real.sqrt (∫ z, ∫ z', ‖fderiv ℝ (fun a => O.P s t' a z' - O.P s t a z') z‖ ^ 2 ∂μ ∂μ)
      ≤ (1 + κ) * (Real.sqrt (∫ z, ∫ z', ‖fderiv ℝ (fun a => O.P t t' a z') z‖ ^ 2 ∂μ ∂μ)
        + Real.sqrt (a₁ * a₂) * Real.sqrt (∫ z, ∫ z', (O.P t t' z z') ^ 2 ∂μ ∂μ)) := by
  have hXc : Continuous (fun p : Phase × Phase => X p.1 p.2) := hXC1.continuous
  set P : Phase → Phase → ℝ := O.P t t' with hPdef
  have hPC1 : ContDiff ℝ 1 (fun p : Phase × Phase => P p.1 p.2) := O.P_C1 t ht t' ht'
  have hPc : Continuous (fun p : Phase × Phase => P p.1 p.2) := hPC1.continuous
  have hPb : ∀ z z', |P z z'| ≤ C' / d := fun z z' => O.P_sup t ht t' ht' z z'
  obtain ⟨B, hB⟩ := hXb
  obtain ⟨DX, hDX⟩ := hXD
  obtain ⟨DP, hDP⟩ := hPD
  obtain ⟨EX, -, -, hEX⟩ := sdx_D_bdd hDX
  obtain ⟨EP, -, hEP, -⟩ := sdx_D_bdd hDP
  obtain ⟨hQc, hQb⟩ := sdx_kc_props (μ := μ) hPc hXc hPb hB
  set Q : Phase → Phase → ℝ := kernelComposition μ P X with hQdef
  -- the derivative of the increment in the first mark
  have hder : ∀ z z' : Phase, fderiv ℝ (fun a => O.P s t' a z' - O.P s t a z') z
      = sdx_D1 P z z' + (∫ w, P w z' • sdx_D2 X w z ∂μ) + (∫ w, X w z' • sdx_D1 P z w ∂μ)
        + ∫ w, Q w z' • sdx_D2 X w z ∂μ := by
    intro z z'
    have hfun : (fun a => O.P s t' a z' - O.P s t a z')
        = fun a => P a z' + (∫ w, X w a * P w z' ∂μ) + (∫ w, P a w * X w z' ∂μ)
          + ∫ w, X w a * Q w z' ∂μ := by
      funext a
      rw [sdx_increment O hs ht ht' X hXc ⟨B, hB⟩ hX a z']
      simp only [hQdef, hPdef, kernelComposition, ← integral_const_mul, ← mul_assoc]
    have h1 := sdx_D1_has hPC1 z z'
    have h2 := sdx_deriv_int (μ := μ) (G := X) (Gd := sdx_D2 X) (c := fun w => P w z') hXc
      (sdx_D2_cont hXC1) (sdx_D2_has hXC1) (hPc.comp (continuous_id.prodMk continuous_const))
      hB hEX (fun w => hPb w z') z
    have h3 := sdx_deriv_int (μ := μ) (G := fun w a => P a w) (Gd := fun w a => sdx_D1 P a w)
      (c := fun w => X w z') (hPc.comp continuous_swap) ((sdx_D1_cont hPC1).comp continuous_swap)
      (fun w a => sdx_D1_has hPC1 a w) (hXc.comp (continuous_id.prodMk continuous_const))
      (fun w a => hPb a w) (fun w a => hEP a w) (fun w => hB w z') z
    have h4 := sdx_deriv_int (μ := μ) (G := X) (Gd := sdx_D2 X) (c := fun w => Q w z') hXc
      (sdx_D2_cont hXC1) (sdx_D2_has hXC1) (hQc.comp (continuous_id.prodMk continuous_const))
      hB hEX (fun w => hQb w z') z
    rw [hfun]
    exact (((h1.add h2).add h3).add h4).fderiv
  have hslot1 : ∀ (F : Phase → Phase → ℝ), ContDiff ℝ 1 (fun p : Phase × Phase => F p.1 p.2) →
      ∀ z w, fderiv ℝ (fun a => F a w) z = sdx_D1 F z w := fun F hF z w =>
    (sdx_D1_has hF z w).fderiv
  have hslot2 : ∀ w z, fderiv ℝ (fun a => X w a) z = sdx_D2 X w z := fun w z =>
    (sdx_D2_has hXC1 w z).fderiv
  -- the basic bounded measurable kernels
  set k : Phase → Phase → ℝ := fun w z => ‖sdx_D2 X w z‖ with hkdef
  set G : Phase → Phase → ℝ := fun z w => ‖sdx_D1 P z w‖ with hGdef
  have hk : sdx_BM k := ⟨(sdx_D2_cont hXC1).norm.measurable, EX, fun w z => by
    rw [abs_of_nonneg (norm_nonneg _)]; exact hEX w z⟩
  have hG : sdx_BM G := ⟨(sdx_D1_cont hPC1).norm.measurable, EP, fun w z => by
    rw [abs_of_nonneg (norm_nonneg _)]; exact hEP w z⟩
  have hP : sdx_BM P := ⟨hPc.measurable, _, hPb⟩
  have hXm : sdx_BM X := ⟨hXc.measurable, B, hB⟩
  have hk0 : ∀ w z, 0 ≤ k w z := fun w z => norm_nonneg _
  have hk1 : ∀ z, ∫ w, k w z ∂μ ≤ a₁ := fun z => by
    have h := ha1 z
    simp only [hslot2] at h
    exact h
  have hk2 : ∀ w, ∫ z, k w z ∂μ ≤ a₂ := fun w => by
    have h := ha2 w
    simp only [hslot2] at h
    exact h
  have hκ0 : 0 ≤ κ := (integral_nonneg fun z' => abs_nonneg (X 0 z')).trans (hκ1 0)
  set R : Phase → Phase → ℝ := fun w z' => ∫ w', |P w w'| * |X w' z'| ∂μ with hRdef
  have hR : sdx_BM R := sdx_BM_comp (sdx_BM_abs hP) (sdx_BM_abs hXm)
  set b1 : Phase → Phase → ℝ := fun z z' => ∫ w, k w z * |P w z'| ∂μ with hb1def
  set b2 : Phase → Phase → ℝ := fun z z' => ∫ w, k w z * R w z' ∂μ with hb2def
  set c : Phase → Phase → ℝ := fun z z' => ∫ w, |X w z'| * G z w ∂μ with hcdef
  have hb1 : sdx_BM b1 := sdx_BM_comp (sdx_BM_swap hk) (sdx_BM_abs hP)
  have hb2 : sdx_BM b2 := sdx_BM_comp (sdx_BM_swap hk) hR
  have hc' : sdx_BM (fun z' z => ∫ w, |X w z'| * G z w ∂μ) :=
    sdx_BM_comp (sdx_BM_swap (sdx_BM_abs hXm)) (sdx_BM_swap hG)
  have hc : sdx_BM c := sdx_BM_swap hc'
  -- the norms of the four terms
  have Nb1 : sdx_N2 μ b1 ≤ Real.sqrt (a₁ * a₂) * sdx_N2 μ P := by
    have h := sdx_N2_schur (μ := μ) hk hk0 (sdx_BM_abs hP) hk1 hk2
    have e : sdx_N2 μ (fun z z' => |P z z'|) = sdx_N2 μ P := by
      unfold sdx_N2
      simp only [sq_abs]
    rwa [e] at h
  have NR : sdx_N2 μ R ≤ κ * sdx_N2 μ P := by
    have hF : sdx_BM (fun w' w => |P w w'|) := sdx_BM_swap (sdx_BM_abs hP)
    have h := sdx_N2_schur (μ := μ) (k := fun w' z' => |X w' z'|) (F := fun w' w => |P w w'|)
      (sdx_BM_abs hXm) (fun _ _ => abs_nonneg _) hF (a₁ := κ) (a₂ := κ) hκ2 hκ1
    have e1 : (fun z' w => ∫ w', |X w' z'| * |P w w'| ∂μ) = fun z' w => R w z' := by
      funext z' w
      exact integral_congr_ae (ae_of_all _ fun w' => mul_comm _ _)
    have e2 : sdx_N2 μ (fun w' w => |P w w'|) = sdx_N2 μ P := by
      rw [sdx_N2_swap (sdx_BM_abs hP)]
      unfold sdx_N2
      simp only [sq_abs]
    rw [e1, e2, sdx_N2_swap hR, Real.sqrt_mul_self hκ0] at h
    exact h
  have Nb2 : sdx_N2 μ b2 ≤ Real.sqrt (a₁ * a₂) * (κ * sdx_N2 μ P) :=
    (sdx_N2_schur (μ := μ) hk hk0 hR hk1 hk2).trans
      (mul_le_mul_of_nonneg_left NR (Real.sqrt_nonneg _))
  have Nc : sdx_N2 μ c ≤ κ * sdx_N2 μ G := by
    have h := sdx_N2_schur (μ := μ) (k := fun w z' => |X w z'|) (F := fun w z => G z w)
      (sdx_BM_abs hXm) (fun _ _ => abs_nonneg _) (sdx_BM_swap hG) (a₁ := κ) (a₂ := κ) hκ2 hκ1
    rw [sdx_N2_swap hG, Real.sqrt_mul_self hκ0] at h
    rw [show c = fun z z' => (fun z' z => ∫ w, |X w z'| * G z w ∂μ) z' z from rfl,
      sdx_N2_swap hc']
    exact h
  -- pointwise bound of the derivative
  have hpt : ∀ z z', ‖fderiv ℝ (fun a => O.P s t' a z' - O.P s t a z') z‖
      ≤ ((G z z' + b1 z z') + b2 z z') + c z z' := by
    intro z z'
    have hVm : Measurable (fun w => ‖sdx_D2 X w z‖) :=
      hk.1.comp (measurable_id.prodMk measurable_const)
    have t2 : ‖∫ w, P w z' • sdx_D2 X w z ∂μ‖ ≤ b1 z z' :=
      sdx_norm_int_le (μ := μ) (c := fun w => P w z') (f := fun w => |P w z'|) (V := fun w => sdx_D2 X w z)
        (fun _ => le_rfl)
        (continuous_abs.measurable.comp (hP.1.comp (measurable_id.prodMk measurable_const)))
        (C := C' / d) (fun w => by rw [abs_abs]; exact hPb w z') hVm (fun w => hEX w z)
    have t4 : ‖∫ w, Q w z' • sdx_D2 X w z ∂μ‖ ≤ b2 z z' := by
      obtain ⟨CR, hCR⟩ := hR.2
      refine sdx_norm_int_le (μ := μ) (c := fun w => Q w z') (f := fun w => R w z') (V := fun w => sdx_D2 X w z)
        (fun w => ?_) (hR.1.comp (measurable_id.prodMk measurable_const))
        (C := CR) (fun w => hCR w z') hVm (fun w => hEX w z)
      show |∫ w', P w w' * X w' z' ∂μ| ≤ ∫ w', |P w w'| * |X w' z'| ∂μ
      refine (abs_integral_le_integral_abs).trans (le_of_eq ?_)
      simp only [abs_mul]
    have t3 : ‖∫ w, X w z' • sdx_D1 P z w ∂μ‖ ≤ c z z' := by
      have h := sdx_norm_int_le (μ := μ) (c := fun w => X w z') (f := fun w => |X w z'|)
        (V := fun w => sdx_D1 P z w) (fun _ => le_rfl)
        (continuous_abs.measurable.comp (hXm.1.comp (measurable_id.prodMk measurable_const)))
        (C := B) (fun w => by rw [abs_abs]; exact hB w z')
        (hG.1.comp (measurable_const.prodMk measurable_id)) (E := EP) (fun w => hEP z w)
      refine h.trans (le_of_eq (integral_congr_ae (ae_of_all _ fun w => mul_comm _ _)))
    rw [hder z z']
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add ((norm_add_le _ _).trans (add_le_add le_rfl t2)) t3)) t4) |>.trans
      (le_of_eq ?_)
    ring
  -- assemble
  have hLBM : sdx_BM (fun z z' => ‖fderiv ℝ (fun a => O.P s t' a z' - O.P s t a z') z‖) := by
    have hm : Measurable (fun p : Phase × Phase =>
        ‖fderiv ℝ (fun a => O.P s t' a p.2 - O.P s t a p.2) p.1‖) := by
      have e : (fun p : Phase × Phase => fderiv ℝ (fun a => O.P s t' a p.2 - O.P s t a p.2) p.1)
          = fun p => sdx_D1 (O.P s t') p.1 p.2 - sdx_D1 (O.P s t) p.1 p.2 := by
        funext p
        exact ((sdx_D1_has (O.P_C1 s hs t' ht') p.1 p.2).sub
          (sdx_D1_has (O.P_C1 s hs t ht) p.1 p.2)).fderiv
      have hc0 : Continuous (fun p : Phase × Phase =>
          fderiv ℝ (fun a => O.P s t' a p.2 - O.P s t a p.2) p.1) := by
        rw [e]
        exact (sdx_D1_cont (O.P_C1 s hs t' ht')).sub (sdx_D1_cont (O.P_C1 s hs t ht))
      exact hc0.norm.measurable
    have hsum := sdx_BM_add (sdx_BM_add (sdx_BM_add hG hb1) hb2) hc
    obtain ⟨S, hS⟩ := hsum.2
    exact ⟨hm, S, fun z z' => by
      rw [abs_of_nonneg (norm_nonneg _)]
      exact (hpt z z').trans ((le_abs_self _).trans (hS z z'))⟩
  have hsum := sdx_BM_add (sdx_BM_add (sdx_BM_add hG hb1) hb2) hc
  have h1 := sdx_N2_mono (μ := μ) hLBM hsum (fun _ _ => norm_nonneg _) hpt
  have h2 := sdx_N2_add (μ := μ) (sdx_BM_add (sdx_BM_add hG hb1) hb2) hc
  have h3 := sdx_N2_add (μ := μ) (sdx_BM_add hG hb1) hb2
  have h4 := sdx_N2_add (μ := μ) hG hb1
  have eG : Real.sqrt (∫ z, ∫ z', ‖fderiv ℝ (fun a => P a z') z‖ ^ 2 ∂μ ∂μ) = sdx_N2 μ G := by
    unfold sdx_N2
    simp only [hslot1 P hPC1, hGdef]
  change sdx_N2 μ (fun z z' => ‖fderiv ℝ (fun a => O.P s t' a z' - O.P s t a z') z‖)
    ≤ (1 + κ) * (Real.sqrt (∫ z, ∫ z', ‖fderiv ℝ (fun a => P a z') z‖ ^ 2 ∂μ ∂μ)
      + Real.sqrt (a₁ * a₂) * sdx_N2 μ P)
  rw [eG]
  nlinarith [h1, h2, h3, h4, Nb1, Nb2, Nc]

end RieszChaos.ProofsB
