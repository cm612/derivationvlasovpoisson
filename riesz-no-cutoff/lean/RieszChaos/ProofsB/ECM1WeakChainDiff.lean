module

public import RieszChaos.Proofs.KernelP13
public import RieszChaos.ProofsB.ECM1WeakChainBase
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

@[expose] public section

open MeasureTheory Set Filter Topology Asymptotics
open scoped Topology Interval InnerProduct InnerProductSpace

namespace RieszChaos.ProofsB.M6

open RieszChaos RieszChaos.Proofs
variable {μ : Measure Phase} [IsProbabilityMeasure μ] {Kx : ℝ → Phase → Phase → ℝ}

/-! ### Differentiation of the interval integrals and `C¹` in the phase -/

section Diff

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

lemma kp8_fderiv_le {F : X → ℝ → ℝ} (hF : Continuous (fun q : X × ℝ => F q.1 q.2))
    (hdiff : ∀ r x, DifferentiableAt ℝ (fun y => F y r) x)
    (hD : Continuous (fun q : X × ℝ => fderiv ℝ (fun y => F y q.2) q.1)) {a b : ℝ}
    (hab : a ≤ b) (x : X) :
    HasFDerivAt (fun y => ∫ r in a..b, F y r) (∫ r in a..b, fderiv ℝ (fun y => F y r) x) x := by
  simp only [intervalIntegral.integral_of_le hab]
  refine hasFDerivAt_integral_of_continuousOn_fderiv (μ := volume) (F := F) (x₀ := x)
    (u := Set.univ) Filter.univ_mem (k := Set.Icc a b) (s := Set.Ioc a b)
    isCompact_Icc measurableSet_Ioc measure_Ioc_lt_top.ne Set.Ioc_subset_Icc_self
    hF.continuousOn (fun r _ => fun y _ => (hdiff r y).differentiableWithinAt) ?_
  exact hD.continuousOn


section Kc

lemma kp8_fderiv_intv {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {F : X → ℝ → ℝ}
    (hF : Continuous (fun q : X × ℝ => F q.1 q.2))
    (hdiff : ∀ r x, DifferentiableAt ℝ (fun y => F y r) x)
    (hD : Continuous (fun q : X × ℝ => fderiv ℝ (fun y => F y q.2) q.1)) (a b : ℝ) (x : X) :
    HasFDerivAt (fun y => ∫ r in a..b, F y r)
      (∫ r in a..b, fderiv ℝ (fun y => F y r) x) x := by
  rcases le_total a b with hab | hab
  · exact kp8_fderiv_le hF hdiff hD hab x
  · have h := kp8_fderiv_le hF hdiff hD hab x
    have e1 : (fun y => ∫ r in a..b, F y r) = fun y => -∫ r in b..a, F y r :=
      funext fun y => by rw [intervalIntegral.integral_symm b a]
    have e2 : (∫ r in a..b, fderiv ℝ (fun y => F y r) x)
        = -∫ r in b..a, fderiv ℝ (fun y => F y r) x := by
      rw [intervalIntegral.integral_symm b a]
    rw [e1, e2]
    exact h.neg

lemma kp8_contDiff_intv {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {F : X → ℝ → ℝ}
    (hF : Continuous (fun q : X × ℝ => F q.1 q.2))
    (hdiff : ∀ r x, DifferentiableAt ℝ (fun y => F y r) x)
    (hD : Continuous (fun q : X × ℝ => fderiv ℝ (fun y => F y q.2) q.1)) (a b : ℝ) :
    ContDiff ℝ 1 (fun y => ∫ r in a..b, F y r) := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun y => (kp8_fderiv_intv hF hdiff hD a b y).differentiableAt, ?_⟩
  have e : fderiv ℝ (fun y => ∫ r in a..b, F y r)
      = fun x => ∫ r in a..b, fderiv ℝ (fun y => F y r) x :=
    funext fun x => (kp8_fderiv_intv hF hdiff hD a b x).fderiv
  rw [e]
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun x r => fderiv ℝ (fun y => F y r) x) hD a b

/-- The nested primitive `x ↦ ∫ₛʳ B r r' x dr'` (outer parameter `r`). -/
noncomputable def kpG (hK : WKernel μ Kx) (Tx : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ))
    (s r : ℝ) (x : Phase × Phase) : ℝ :=
  ∫ r' in s..r, kpB hK Tx r r' x.1 x.2

/-- Uniform bound of `kpBd` for `|r|,|r'| ≤ R`. -/
lemma kpBd_bound_R (hK : WKernel μ Kx) {Tx : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)}
    (hTc : Continuous Tx) {M : ℝ} (hM : ∀ r, ‖Tx r‖ ≤ M) {R : ℝ} (hR : 0 ≤ R) :
    ∃ Cb, 0 ≤ Cb ∧ ∀ r r' : ℝ, |r| ≤ R → |r'| ≤ R → ∀ x : Phase × Phase,
      ‖kpBd hK Tx r r' x‖ ≤ Cb := by
  have hC0 : 0 ≤ hK.bd.choose := hK.bd.choose_spec.1
  have hD1 : 0 ≤ hK.dbd.choose * ‖(ContinuousLinearMap.inl ℝ Phase Phase :
      Phase →L[ℝ] Phase × Phase)‖ := mul_nonneg hK.dbd.choose_spec.1 (norm_nonneg _)
  have hD2 : 0 ≤ hK.dbd.choose * ‖(ContinuousLinearMap.inr ℝ Phase Phase :
      Phase →L[ℝ] Phase × Phase)‖ := mul_nonneg hK.dbd.choose_spec.1 (norm_nonneg _)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hE : 0 ≤ ‖(1 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)‖ := norm_nonneg _
  have hE2 : 0 ≤ ‖(1 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)‖ * Real.exp (M * (2 * R)) :=
    mul_nonneg hE (Real.exp_pos _).le
  refine ⟨(‖(1 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)‖ * Real.exp (M * (2 * R)) * hK.bd.choose) *
      (hK.dbd.choose * ‖(ContinuousLinearMap.inl ℝ Phase Phase : Phase →L[ℝ] Phase × Phase)‖)
    + hK.bd.choose * ((‖(1 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)‖ * Real.exp (M * (2 * R))) *
      (hK.dbd.choose * ‖(ContinuousLinearMap.inr ℝ Phase Phase : Phase →L[ℝ] Phase × Phase)‖)),
    add_nonneg (mul_nonneg (mul_nonneg hE2 hC0) hD1) (mul_nonneg hC0 (mul_nonneg hE2 hD2)), ?_⟩
  intro r r' _ _ x
  have hdist : |r - r'| ≤ 2 * R := by
    have := abs_sub r r'
    have := (abs_le.1 ‹|r| ≤ R›)
    have := (abs_le.1 ‹|r'| ≤ R›)
    linarith
  have hexp : Real.exp (M * |r - r'|) ≤ Real.exp (M * (2 * R)) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hdist hM0)
  refine (kpBd_norm_le hK hTc hM r r' x).trans (add_le_add ?_ ?_)
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hexp hE) hC0) hD1
  · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hexp hE) hD2) hC0

lemma kpG_fderiv (hK : WKernel μ Kx) {Tx : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)}
    (hTc : Continuous Tx) {M : ℝ} (hM : ∀ r, ‖Tx r‖ ≤ M) (s r : ℝ) (x : Phase × Phase) :
    HasFDerivAt (fun y => kpG hK Tx s r y) (∫ r' in s..r, kpBd hK Tx r r' x) x := by
  have hF : Continuous (fun q : (Phase × Phase) × ℝ => kpB hK Tx r q.2 q.1.1 q.1.2) :=
    (kpB_continuous hK hTc hM).comp (f := fun q : (Phase × Phase) × ℝ =>
      (r, q.2, q.1.1, q.1.2)) (by fun_prop)
  set R : ℝ := |s| + |r| + 1 with hRdef
  have hR0 : 0 ≤ R := by rw [hRdef]; positivity
  obtain ⟨Cb, hCb0, hCb⟩ := kpBd_bound_R hK hTc hM hR0
  have hrR : |r| ≤ R := by rw [hRdef]; linarith [abs_nonneg s]
  have hC : ∀ᵐ r' ∂(volume : Measure ℝ), r' ∈ Ι s r →
      ∀ x : Phase × Phase,
        ‖fderiv ℝ (fun y => kpB hK Tx r r' y.1 y.2) x‖ ≤ Cb := by
    filter_upwards with r' hr' x
    rw [(kpB_hasFDerivAt hK Tx r r' x).fderiv]
    apply hCb r r' hrR
    have hmem : r' ∈ Set.uIcc s r := Set.uIoc_subset_uIcc hr'
    rw [Set.mem_uIcc] at hmem
    rw [abs_le]
    rcases hmem with ⟨h2, h3⟩ | ⟨h2, h3⟩
    · constructor <;> linarith [neg_abs_le s, le_abs_self s, neg_abs_le r, le_abs_self r]
    · constructor <;> linarith [neg_abs_le s, le_abs_self s, neg_abs_le r, le_abs_self r]
  have h := wk_kp8_fderiv_intv_m (F := fun y r' => kpB hK Tx r r' y.1 y.2) hF
    (fun r' y => (kpB_hasFDerivAt hK Tx r r' y).differentiableAt) s r
    (bound := fun _ : ℝ => Cb) intervalIntegrable_const hC x
  have e : (∫ r' in s..r, fderiv ℝ (fun y => kpB hK Tx r r' y.1 y.2) x)
      = ∫ r' in s..r, kpBd hK Tx r r' x :=
    intervalIntegral.integral_congr fun r' _ => (kpB_hasFDerivAt hK Tx r r' x).fderiv
  rwa [e] at h

lemma kpG_fderiv_cont_fixed (hK : WKernel μ Kx) {Tx : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)}
    (hTc : Continuous Tx) {M : ℝ} (hM : ∀ r, ‖Tx r‖ ≤ M) (s r : ℝ) :
    Continuous (fun x : Phase × Phase => fderiv ℝ (fun y => kpG hK Tx s r y) x) := by
  have he : (fun x : Phase × Phase => fderiv ℝ (fun y => kpG hK Tx s r y) x)
      = fun x => ∫ r' in s..r, kpBd hK Tx r r' x := by
    funext x
    exact (kpG_fderiv hK hTc hM s r x).fderiv
  rw [he]
  set R : ℝ := |s| + |r| + 1 with hRdef
  have hR0 : 0 ≤ R := by rw [hRdef]; positivity
  obtain ⟨Cb, hCb0, hCb⟩ := kpBd_bound_R hK hTc hM hR0
  have hrR : |r| ≤ R := by rw [hRdef]; linarith [abs_nonneg s]
  refine intervalIntegral.continuous_of_dominated_interval (μ := volume)
    (F := fun x r' => kpBd hK Tx r r' x) (bound := fun _ : ℝ => Cb)
    (a := s) (b := r) ?_ ?_ intervalIntegrable_const ?_
  · intro x
    have hm := kpBd_measurable_joint hK hTc hM
    have hmap : Continuous fun r' : ℝ => ((r, r'), x) :=
      ((continuous_const (y := r)).prodMk continuous_id).prodMk
        (continuous_const (y := x))
    exact (hm.comp hmap.measurable).aestronglyMeasurable
  · intro x
    filter_upwards with r' hr'
    have hmem : r' ∈ Set.uIcc s r := Set.uIoc_subset_uIcc hr'
    rw [Set.mem_uIcc] at hmem
    have hr'R : |r'| ≤ R := by
      rw [abs_le]
      rcases hmem with ⟨h2, h3⟩ | ⟨h2, h3⟩ <;>
      constructor <;> linarith [neg_abs_le s, le_abs_self s, neg_abs_le r, le_abs_self r,
        abs_nonneg s, abs_nonneg r]
    exact hCb r r' hrR hr'R x
  · filter_upwards with r' _
    exact kpBd_cont_fixed hK hTc hM r r'

lemma kpG_cont (hK : WKernel μ Kx) {Tx : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)}
    (hTc : Continuous Tx) {M : ℝ} (hM : ∀ r, ‖Tx r‖ ≤ M) (s : ℝ) :
    Continuous (fun q : (Phase × Phase) × ℝ => kpG hK Tx s q.2 q.1) := by
  have hF : Continuous (fun q : ((Phase × Phase) × ℝ) × ℝ =>
      kpB hK Tx q.1.2 q.2 q.1.1.1 q.1.1.2) :=
    (kpB_continuous hK hTc hM).comp (f := fun q : ((Phase × Phase) × ℝ) × ℝ =>
      (q.1.2, q.2, q.1.1.1, q.1.1.2)) (by fun_prop)
  exact kp7_cont_var (F := fun (q : (Phase × Phase) × ℝ) r' =>
      kpB hK Tx q.2 r' q.1.1 q.1.2) hF (a := fun _ : (Phase × Phase) × ℝ => s)
    (b := fun q : (Phase × Phase) × ℝ => q.2) continuous_const continuous_snd

/-- Derivative of `kpC` in the phase pair, with explicit formula. -/
lemma kpC_hasFDerivAt_phase (hK : WKernel μ Kx) {Tx : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)}
    (hTc : Continuous Tx) {M : ℝ} (hM : ∀ r, ‖Tx r‖ ≤ M) (t s : ℝ) (x : Phase × Phase) :
    HasFDerivAt (fun y => kpC hK Tx t s y.1 y.2)
      (-(∫ r in s..t, fderiv ℝ (fun y : Phase × Phase => Kx r y.1 y.2) x)
        + ∫ r in s..t, ∫ r' in s..r, kpBd hK Tx r r' x) x := by
  have hFK : Continuous (fun q : (Phase × Phase) × ℝ => Kx q.2 q.1.1 q.1.2) :=
    hK.cont.comp (f := fun q : (Phase × Phase) × ℝ => (q.2, q.1.1, q.1.2)) (by fun_prop)
  have hdiffK : ∀ (r : ℝ) (x : Phase × Phase),
      DifferentiableAt ℝ (fun y : Phase × Phase => Kx r y.1 y.2) x :=
    fun r x => ((hK.diff r).differentiable one_ne_zero) x
  set R : ℝ := |s| + |t| + 1 with hRdef
  have hR0 : 0 ≤ R := by rw [hRdef]; positivity
  obtain ⟨Cb, hCb0, hCb⟩ := kpBd_bound_R hK hTc hM hR0
  have h1 := (wk_kp8_fderiv_intv_m (F := fun (y : Phase × Phase) (r : ℝ) => Kx r y.1 y.2)
    hFK hdiffK s t (bound := fun _ : ℝ => hK.dbd.choose) intervalIntegrable_const
    (Filter.Eventually.of_forall fun r _ y => hK.dbd.choose_spec.2 r y) x).neg
  have hGcont : Continuous (fun q : (Phase × Phase) × ℝ => kpG hK Tx s q.2 q.1) :=
    kpG_cont hK hTc hM s
  have hC2 : ∀ᵐ r ∂(volume : Measure ℝ), r ∈ Ι s t →
      ∀ x : Phase × Phase,
        ‖fderiv ℝ (fun y => kpG hK Tx s r y) x‖ ≤ Cb * (2 * R) := by
    filter_upwards with r hr x
    rw [(kpG_fderiv hK hTc hM s r x).fderiv]
    have hrR : |r| ≤ R := by
      have h1 := wk_abs_le_max_of_mem_uIcc (Set.uIoc_subset_uIcc hr)
      have h2 : max |s| |t| ≤ R := by
        rw [hRdef]
        exact max_le (by linarith [abs_nonneg s, abs_nonneg t])
          (by linarith [abs_nonneg s, abs_nonneg t])
      linarith
    have hsR : |s| ≤ R := by
      rw [hRdef]; linarith [abs_nonneg s, abs_nonneg t]
    have hb : ∀ r' ∈ Set.uIoc s r, ‖kpBd hK Tx r r' x‖ ≤ Cb := by
      intro r' hr'
      have hmem' : r' ∈ Set.uIcc s r := Set.uIoc_subset_uIcc hr'
      have hr'R : |r'| ≤ R := by
        have h1 := wk_abs_le_max_of_mem_uIcc hmem'
        have h2 : max |s| |r| ≤ R := max_le hsR hrR
        linarith
      exact hCb r r' hrR hr'R x
    have hlen : |r - s| ≤ 2 * R := by
      rw [abs_le]
      constructor <;> linarith [abs_le.1 hrR, abs_le.1 hsR]
    calc ‖∫ r' in s..r, kpBd hK Tx r r' x‖ ≤ Cb * |r - s| :=
          intervalIntegral.norm_integral_le_of_norm_le_const hb
      _ ≤ Cb * (2 * R) := mul_le_mul_of_nonneg_left hlen hCb0
  have h2 := wk_kp8_fderiv_intv_m (F := fun (y : Phase × Phase) (r : ℝ) => kpG hK Tx s r y)
    hGcont (fun r x => (kpG_fderiv hK hTc hM s r x).differentiableAt) s t
    (bound := fun _ : ℝ => Cb * (2 * R)) intervalIntegrable_const hC2 x
  have e : (∫ r in s..t, fderiv ℝ (fun y => kpG hK Tx s r y) x)
      = ∫ r in s..t, ∫ r' in s..r, kpBd hK Tx r r' x :=
    intervalIntegral.integral_congr fun r _ => (kpG_fderiv hK hTc hM s r x).fderiv
  rw [e] at h2
  exact h1.add h2

/-- Continuity in `x` of the phase derivative of `kpC` at fixed parameters. -/
lemma kpC_fderiv_cont_fixed (hK : WKernel μ Kx) {Tx : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)}
    (hTc : Continuous Tx) {M : ℝ} (hM : ∀ r, ‖Tx r‖ ≤ M) (t s : ℝ) :
    Continuous (fun x : Phase × Phase =>
      fderiv ℝ (fun y => kpC hK Tx t s y.1 y.2) x) := by
  have he : (fun x : Phase × Phase => fderiv ℝ (fun y => kpC hK Tx t s y.1 y.2) x)
      = fun x => -(∫ r in s..t, fderiv ℝ (fun y : Phase × Phase => Kx r y.1 y.2) x)
        + ∫ r in s..t, ∫ r' in s..r, kpBd hK Tx r r' x := by
    funext x
    exact (kpC_hasFDerivAt_phase hK hTc hM t s x).fderiv
  rw [he]
  set R : ℝ := |s| + |t| + 1 with hRdef
  have hR0 : 0 ≤ R := by rw [hRdef]; positivity
  obtain ⟨Cb, hCb0, hCb⟩ := kpBd_bound_R hK hTc hM hR0
  -- measurability of the inner symbolic integral (joint in x and r)
  have hm_inner : StronglyMeasurable (fun q : (Phase × Phase) × ℝ =>
      ∫ r' in s..q.2, kpBd hK Tx q.2 r' q.1) := by
    have hf : Measurable (fun p : ((Phase × Phase) × ℝ) × ℝ =>
        kpBd hK Tx p.1.2 p.2 p.1.1) :=
      kpBd_measurable_reindex hK hTc hM
    exact wk_stronglyMeasurable_intervalIntegral_param (f := fun p : ((Phase × Phase) × ℝ) × ℝ =>
      kpBd hK Tx p.1.2 p.2 p.1.1) hf s
  -- bound on the inner integral for r in [s,t]
  have hinner_bd : ∀ᵐ r ∂(volume : Measure ℝ), r ∈ Ι s t →
      ∀ x : Phase × Phase, ‖∫ r' in s..r, kpBd hK Tx r r' x‖ ≤ Cb * (2 * R) := by
    filter_upwards with r hr x
    have hrR : |r| ≤ R := by
      have h1 := wk_abs_le_max_of_mem_uIcc (Set.uIoc_subset_uIcc hr)
      have h2 : max |s| |t| ≤ R := by
        rw [hRdef]
        exact max_le (by linarith [abs_nonneg s, abs_nonneg t])
          (by linarith [abs_nonneg s, abs_nonneg t])
      linarith
    have hsR : |s| ≤ R := by
      rw [hRdef]; linarith [abs_nonneg s, abs_nonneg t]
    have hb : ∀ r' ∈ Set.uIoc s r, ‖kpBd hK Tx r r' x‖ ≤ Cb := by
      intro r' hr'
      have hmem' : r' ∈ Set.uIcc s r := Set.uIoc_subset_uIcc hr'
      have hr'R : |r'| ≤ R := by
        have h1 := wk_abs_le_max_of_mem_uIcc hmem'
        have h2 : max |s| |r| ≤ R := max_le hsR hrR
        linarith
      exact hCb r r' hrR hr'R x
    have hlen : |r - s| ≤ 2 * R := by
      rw [abs_le]
      constructor <;> linarith [abs_le.1 hrR, abs_le.1 hsR]
    calc ‖∫ r' in s..r, kpBd hK Tx r r' x‖ ≤ Cb * |r - s| :=
          intervalIntegral.norm_integral_le_of_norm_le_const hb
      _ ≤ Cb * (2 * R) := mul_le_mul_of_nonneg_left hlen hCb0
  have hKint_cont : Continuous (fun x : Phase × Phase =>
      ∫ r in s..t, fderiv ℝ (fun y : Phase × Phase => Kx r y.1 y.2) x) := by
    have hm := wk_measurable_fderiv_phase hK.cont
    refine intervalIntegral.continuous_of_dominated_interval (μ := volume)
      (F := fun x r => fderiv ℝ (fun y : Phase × Phase => Kx r y.1 y.2) x)
      (bound := fun _ : ℝ => hK.dbd.choose) (a := s) (b := t) ?_ ?_
      intervalIntegrable_const ?_
    · intro x
      have hcont : Continuous fun r : ℝ => (r, x) :=
        continuous_id.prodMk (continuous_const (y := x))
      have hcomp : Measurable (fun r : ℝ =>
          fderiv ℝ (fun y : Phase × Phase => Kx r y.1 y.2) x) := by
        simpa only [Function.comp_apply] using wk_meas_comp hm hcont.measurable
      exact hcomp.aestronglyMeasurable
    · intro x; filter_upwards with r _
      exact hK.dbd.choose_spec.2 r x
    · filter_upwards with r _
      exact (hK.diff r).continuous_fderiv one_ne_zero
  have hGint_cont : Continuous (fun x : Phase × Phase =>
      ∫ r in s..t, ∫ r' in s..r, kpBd hK Tx r r' x) := by
    refine intervalIntegral.continuous_of_dominated_interval (μ := volume)
      (F := fun x r => ∫ r' in s..r, kpBd hK Tx r r' x)
      (bound := fun _ : ℝ => Cb * (2 * R)) (a := s) (b := t) ?_ ?_
      intervalIntegrable_const ?_
    · intro x
      have hcont : Continuous fun r : ℝ => (x, r) :=
        (continuous_const (y := x)).prodMk continuous_id
      exact (hm_inner.comp_measurable hcont.measurable).aestronglyMeasurable
    · intro x
      filter_upwards [hinner_bd] with r hr hmem
      exact hr hmem x
    · filter_upwards with r hr
      refine intervalIntegral.continuous_of_dominated_interval (μ := volume)
        (F := fun x r' => kpBd hK Tx r r' x) (bound := fun _ : ℝ => Cb)
        (a := s) (b := r) ?_ ?_ intervalIntegrable_const ?_
      · intro x
        have hm : Measurable (fun q : (ℝ × ℝ) × (Phase × Phase) =>
            (kpBd hK Tx q.1.1 q.1.2 q.2 : (Phase × Phase) →L[ℝ] ℝ)) :=
          kpBd_measurable_joint hK hTc hM
        have hcont : Continuous fun r' : ℝ => ((r, r'), x) :=
          ((continuous_const (y := r)).prodMk continuous_id).prodMk
            (continuous_const (y := x))
        have hcomp : Measurable (fun r' : ℝ => kpBd hK Tx r r' x) := by
          simpa only [Function.comp_apply] using wk_meas_comp hm hcont.measurable
        exact hcomp.aestronglyMeasurable
      · intro x; filter_upwards with r' hr''
        have hmem' : r' ∈ Set.uIcc s r := Set.uIoc_subset_uIcc hr''
        have hrR : |r| ≤ R := by
          have h1 := wk_abs_le_max_of_mem_uIcc (Set.uIoc_subset_uIcc hr)
          have h2 : max |s| |t| ≤ R := by
            rw [hRdef]
            exact max_le (by linarith [abs_nonneg s, abs_nonneg t])
              (by linarith [abs_nonneg s, abs_nonneg t])
          linarith
        have hsR : |s| ≤ R := by
          rw [hRdef]; linarith [abs_nonneg s, abs_nonneg t]
        have hr'R : |r'| ≤ R := by
          have h1 := wk_abs_le_max_of_mem_uIcc hmem'
          have h2 : max |s| |r| ≤ R := max_le hsR hrR
          linarith
        exact hCb r r' hrR hr'R x
      · filter_upwards with r' _
        exact kpBd_cont_fixed hK hTc hM r r'
  exact hKint_cont.neg.add hGint_cont

/-- `kpC t s` is `C¹` in the phase pair `(z,z')`. -/
theorem kpC_contDiff (hK : WKernel μ Kx) {Tx : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)}
    (hTc : Continuous Tx) {M : ℝ} (hM : ∀ r, ‖Tx r‖ ≤ M) (t s : ℝ) :
    ContDiff ℝ 1 (fun y : Phase × Phase => kpC hK Tx t s y.1 y.2) := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun y => (kpC_hasFDerivAt_phase hK hTc hM t s y).differentiableAt, ?_⟩
  exact kpC_fderiv_cont_fixed hK hTc hM t s

/-- Uniform bound of the phase derivative of `kpC` for times in `[-R,R]`. -/
theorem kpC_fderiv_bound (hK : WKernel μ Kx) {Tx : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)}
    (hTc : Continuous Tx) {M : ℝ} (hM : ∀ r, ‖Tx r‖ ≤ M) {R : ℝ} (hR : 0 ≤ R) :
    ∃ C, 0 ≤ C ∧ ∀ t ∈ Icc (-R) R, ∀ s ∈ Icc (-R) R, ∀ x : Phase × Phase,
      ‖fderiv ℝ (fun y => kpC hK Tx t s y.1 y.2) x‖ ≤ C := by
  obtain ⟨Cb, hCb0, hCb⟩ := kpBd_bound_R hK hTc hM hR
  have hDC : 0 ≤ hK.dbd.choose := hK.dbd.choose_spec.1
  have hnn : 0 ≤ (hK.dbd.choose + Cb * (2 * R)) * (2 * R) :=
    mul_nonneg (add_nonneg hDC (mul_nonneg hCb0 (by linarith))) (by linarith)
  refine ⟨(hK.dbd.choose + Cb * (2 * R)) * (2 * R), hnn, ?_⟩
  intro t ht s hs x
  rw [(kpC_hasFDerivAt_phase hK hTc hM t s x).fderiv]
  have hK' : ‖∫ r in s..t, fderiv ℝ (fun y : Phase × Phase => Kx r y.1 y.2) x‖
      ≤ hK.dbd.choose * |t - s| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun r _ => hK.dbd.choose_spec.2 r x
  have hin : ∀ r ∈ Set.uIoc s t, ‖∫ r' in s..r, kpBd hK Tx r r' x‖ ≤ Cb * (2 * R) := by
    intro r hr
    have hr1 : r ∈ Icc (-R) R := Set.uIcc_subset_Icc hs ht (Set.uIoc_subset_uIcc hr)
    have hb : ∀ r' ∈ Set.uIoc s r, ‖kpBd hK Tx r r' x‖ ≤ Cb := fun r' hr' => by
      have hr2 : r' ∈ Icc (-R) R := Set.uIcc_subset_Icc hs hr1 (Set.uIoc_subset_uIcc hr')
      exact hCb r r' (abs_le.2 ⟨hr1.1, hr1.2⟩) (abs_le.2 ⟨hr2.1, hr2.2⟩) x
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const hb
    have h2 : |r - s| ≤ 2 * R := abs_le.2 ⟨by linarith [hr1.1, hs.2], by linarith [hr1.2, hs.1]⟩
    calc ‖∫ r' in s..r, kpBd hK Tx r r' x‖ ≤ Cb * |r - s| := h1
      _ ≤ Cb * (2 * R) := mul_le_mul_of_nonneg_left h2 hCb0
  have hN := intervalIntegral.norm_integral_le_of_norm_le_const hin
  have hts : |t - s| ≤ 2 * R := abs_le.2 ⟨by linarith [ht.1, hs.2], by linarith [ht.2, hs.1]⟩
  calc _ ≤ ‖-(∫ r in s..t, fderiv ℝ (fun y : Phase × Phase => Kx r y.1 y.2) x)‖ +
        ‖∫ r in s..t, ∫ r' in s..r, kpBd hK Tx r r' x‖ := norm_add_le _ _
    _ = ‖∫ r in s..t, fderiv ℝ (fun y : Phase × Phase => Kx r y.1 y.2) x‖ +
        ‖∫ r in s..t, ∫ r' in s..r, kpBd hK Tx r r' x‖ := by rw [norm_neg]
    _ ≤ hK.dbd.choose * |t - s| + Cb * (2 * R) * |t - s| := add_le_add hK' hN
    _ = (hK.dbd.choose + Cb * (2 * R)) * |t - s| := by ring
    _ ≤ (hK.dbd.choose + Cb * (2 * R)) * (2 * R) :=
        mul_le_mul_of_nonneg_left hts (add_nonneg hDC (mul_nonneg hCb0 (by linarith)))

end Kc

end Diff

end RieszChaos.ProofsB.M6
