module

public import RieszChaos.Proofs.KernelP6

/-!
# The kernel `c(t,s;z,z')` of `U(t,s) - 1` (part 1: continuity)

Let `Tx : ℝ → (L²(μ) →L L²(μ))` be a norm-continuous, bounded family representing the kernel
family `Kx` (`RepresentsIntegralOperator (Kx r) (Tx r)`), and `U = pr_U Tx` its Dyson propagator.
We define
* `kpB r r' z z' = ⟪kpSec r z, U(r,r') (kpSecL r' z')⟫`,
* `kpC t s z z' = -∫ₛᵗ Kx r z z' dr + ∫ₛᵗ ∫ₛʳ kpB r r' z z' dr' dr`,
and prove joint continuity of `kpB` and `kpC`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped InnerProduct InnerProductSpace

namespace RieszChaos.Proofs

variable {μ : Measure Phase} [IsProbabilityMeasure μ] {Kx : ℝ → Phase → Phase → ℝ}

/-- `B r r' z z' = ⟪kpSec r z, U(r,r') (kpSecL r' z')⟫`. -/
noncomputable def kpB (hK : GlobalKernel μ Kx) (Tx : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ))
    (r r' : ℝ) (z z' : Phase) : ℝ :=
  inner ℝ (kpSec hK r z) (pr_U Tx r r' (kpSecL hK r' z'))

/-- `c(t,s;z,z') = -∫ₛᵗ K r z z' dr + ∫ₛᵗ ∫ₛʳ B r r' z z' dr' dr`. -/
noncomputable def kpC (hK : GlobalKernel μ Kx) (Tx : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ))
    (t s : ℝ) (z z' : Phase) : ℝ :=
  -(∫ r in s..t, Kx r z z') + ∫ r in s..t, ∫ r' in s..r, kpB hK Tx r r' z z'

/-- Parametric interval integrals with continuous endpoints are jointly continuous. -/
lemma kp7_cont_var {Y E : Type*} [TopologicalSpace Y] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {F : Y → ℝ → E}
    (hF : Continuous (fun q : Y × ℝ => F q.1 q.2)) {a b : Y → ℝ}
    (ha : Continuous a) (hb : Continuous b) :
    Continuous (fun y => ∫ r in a y..b y, F y r) := by
  have hint : ∀ (y : Y) (c : ℝ), IntervalIntegrable (F y) volume (0 : ℝ) c := fun y c =>
    ((hF.comp (f := fun r : ℝ => (y, r)) (by fun_prop))).intervalIntegrable _ _
  have e : (fun y => ∫ r in a y..b y, F y r) =
      fun y => (∫ r in (0 : ℝ)..b y, F y r) - ∫ r in (0 : ℝ)..a y, F y r := by
    funext y
    rw [intervalIntegral.integral_interval_sub_left (hint y (b y)) (hint y (a y))]
  rw [e]
  exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (μ := volume) (a₀ := (0 : ℝ)) (f := F) (s := b) hF hb).sub
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (μ := volume) (a₀ := (0 : ℝ)) (f := F) (s := a) hF ha)

/-- Joint continuity of `kpB` in `(r,r',z,z')`. -/
lemma kpB_continuous (hK : GlobalKernel μ Kx) {Tx : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)}
    (hTc : Continuous Tx) {M : ℝ} (hM : ∀ r, ‖Tx r‖ ≤ M) :
    Continuous (fun p : ℝ × ℝ × Phase × Phase => kpB hK Tx p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  have hU : Continuous (fun p : ℝ × ℝ × Phase × Phase => pr_U Tx p.1 p.2.1) :=
    (kp_pr_U_cont hTc hM).comp
      (f := fun p : ℝ × ℝ × Phase × Phase => (p.1, p.2.1)) (by fun_prop)
  have hS : Continuous (fun p : ℝ × ℝ × Phase × Phase => kpSec hK p.1 p.2.2.1) :=
    (kp_sec_cont hK).comp (f := fun p : ℝ × ℝ × Phase × Phase => (p.1, p.2.2.1)) (by fun_prop)
  have hL : Continuous (fun p : ℝ × ℝ × Phase × Phase => kpSecL hK p.2.1 p.2.2.2) :=
    (kpSecL_cont hK).comp (f := fun p : ℝ × ℝ × Phase × Phase => (p.2.1, p.2.2.2))
      (by fun_prop)
  exact hS.inner (hU.clm_apply hL)

/-- Joint continuity of `kpC` in `(t,s,z,z')`. -/
lemma kpC_continuous (hK : GlobalKernel μ Kx) {Tx : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)}
    (hTc : Continuous Tx) {M : ℝ} (hM : ∀ r, ‖Tx r‖ ≤ M) :
    Continuous (fun p : ℝ × ℝ × Phase × Phase => kpC hK Tx p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  have hBc := kpB_continuous hK hTc hM
  -- integrand of the inner primitive, as a function of `((y,r),r')`
  have hBq : Continuous (fun q : ((ℝ × ℝ × Phase × Phase) × ℝ) × ℝ =>
      kpB hK Tx q.1.2 q.2 q.1.1.2.2.1 q.1.1.2.2.2) :=
    hBc.comp (f := fun q : ((ℝ × ℝ × Phase × Phase) × ℝ) × ℝ =>
      (q.1.2, q.2, q.1.1.2.2.1, q.1.1.2.2.2)) (by fun_prop)
  -- inner primitive `((y,r)) ↦ ∫ r' in s y..r, B r r' z z'`
  have hin : Continuous (fun q : (ℝ × ℝ × Phase × Phase) × ℝ =>
      ∫ r' in q.1.2.1..q.2, kpB hK Tx q.2 r' q.1.2.2.1 q.1.2.2.2) :=
    kp7_cont_var (F := fun q r' => kpB hK Tx q.2 r' q.1.2.2.1 q.1.2.2.2)
      hBq (a := fun q : (ℝ × ℝ × Phase × Phase) × ℝ => q.1.2.1)
      (b := fun q : (ℝ × ℝ × Phase × Phase) × ℝ => q.2) (by fun_prop) (by fun_prop)
  have hout : Continuous (fun y : ℝ × ℝ × Phase × Phase =>
      ∫ r in y.2.1..y.1, ∫ r' in y.2.1..r, kpB hK Tx r r' y.2.2.1 y.2.2.2) :=
    kp7_cont_var (F := fun (y : ℝ × ℝ × Phase × Phase) (r : ℝ) => ∫ r' in y.2.1..r, kpB hK Tx r r' y.2.2.1 y.2.2.2)
      hin (a := fun y : ℝ × ℝ × Phase × Phase => y.2.1) (b := fun y : ℝ × ℝ × Phase × Phase => y.1) (by fun_prop) (by fun_prop)
  have hKc : Continuous (fun q : (ℝ × ℝ × Phase × Phase) × ℝ =>
      Kx q.2 q.1.2.2.1 q.1.2.2.2) :=
    hK.cont.comp (f := fun q : (ℝ × ℝ × Phase × Phase) × ℝ =>
      (q.2, q.1.2.2.1, q.1.2.2.2)) (by fun_prop)
  have hK1 : Continuous (fun y : ℝ × ℝ × Phase × Phase =>
      ∫ r in y.2.1..y.1, Kx r y.2.2.1 y.2.2.2) :=
    kp7_cont_var (F := fun (y : ℝ × ℝ × Phase × Phase) (r : ℝ) => Kx r y.2.2.1 y.2.2.2) hKc
      (a := fun y : ℝ × ℝ × Phase × Phase => y.2.1) (b := fun y : ℝ × ℝ × Phase × Phase => y.1) (by fun_prop) (by fun_prop)
  exact hK1.neg.add hout

/-! ### Derivatives of the sections (joint continuity in parameters) -/

section Sections

variable {Y : Type*} [TopologicalSpace Y]

lemma kp7_sub_sq {g1 g2 : Phase → ℝ} (h1 : MemLp g1 2 μ) (h2 : MemLp g2 2 μ) :
    ‖h1.toLp g1 - h2.toLp g2‖ ^ 2 = ∫ w, (g1 w - g2 w) ^ 2 ∂μ := by
  rw [kp_norm_sq_eq]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (h1.toLp g1) (h2.toLp g2), MemLp.coeFn_toLp h1,
    MemLp.coeFn_toLp h2] with w e1 e2 e3
  rw [e1, Pi.sub_apply, e2, e3]

lemma kp7_int_of_bdd {f : Phase → ℝ} (hf : Continuous f) {K : ℝ} (hK : ∀ w, |f w| ≤ K) :
    Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable K (ae_of_all _ fun w => by
    rw [Real.norm_eq_abs]; exact hK w)

/-- Operator-norm estimate for the difference of two `kpLpD` operators. -/
lemma kp7_LpD_diff {D D' : Phase → Phase → (Phase →L[ℝ] ℝ)}
    (hDc : Continuous (fun p : Phase × Phase => D p.1 p.2))
    (hDc' : Continuous (fun p : Phase × Phase => D' p.1 p.2))
    {C C' : ℝ} (hC : ∀ u w, ‖D u w‖ ≤ C) (hC' : ∀ u w, ‖D' u w‖ ≤ C') (u u' : Phase) :
    ‖kpLpD (μ := μ) hDc hC u - kpLpD (μ := μ) hDc' hC' u'‖
      ≤ Real.sqrt (∫ w, ‖D u w - D' u' w‖ ^ 2 ∂μ) := by
  have hcont : Continuous (fun w => ‖D u w - D' u' w‖ ^ 2) :=
    ((((hDc.comp (continuous_const.prodMk continuous_id)).sub
      (hDc'.comp (continuous_const.prodMk continuous_id))).norm).pow 2)
  have hb : ∀ w, ‖D u w - D' u' w‖ ^ 2 ≤ (C + C') ^ 2 := by
    intro w
    have h1 : ‖D u w - D' u' w‖ ≤ C + C' :=
      (norm_sub_le _ _).trans (add_le_add (hC u w) (hC' u' w))
    exact pow_le_pow_left₀ (norm_nonneg _) h1 2
  have hI : 0 ≤ ∫ w, ‖D u w - D' u' w‖ ^ 2 ∂μ := integral_nonneg fun w => sq_nonneg _
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun h => ?_
  have hsq : ‖(kpLpD (μ := μ) hDc hC u - kpLpD (μ := μ) hDc' hC' u') h‖ ^ 2
      ≤ (Real.sqrt (∫ w, ‖D u w - D' u' w‖ ^ 2 ∂μ) * ‖h‖) ^ 2 := by
    have hsub : (kpLpD (μ := μ) hDc hC u - kpLpD (μ := μ) hDc' hC' u') h
        = kpLpD (μ := μ) hDc hC u h - kpLpD (μ := μ) hDc' hC' u' h := rfl
    rw [hsub, mul_pow, Real.sq_sqrt hI]
    have e := kp7_sub_sq (μ := μ) (g1 := fun w => D u w h) (g2 := fun w => D' u' w h)
      (kp_memLp_D hDc hC u h) (kp_memLp_D hDc' hC' u' h)
    rw [kpLpD_apply hDc hC u h, kpLpD_apply hDc' hC' u' h, e, ← integral_mul_const]
    refine integral_mono_of_nonneg (ae_of_all _ fun w => sq_nonneg _) ?_
      (ae_of_all _ fun w => ?_)
    · refine kp7_int_of_bdd (hcont.mul continuous_const) (K := (C + C') ^ 2 * ‖h‖ ^ 2) ?_
      intro w
      rw [abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_right (hb w) (by positivity)
    · have h1 : ‖(D u w - D' u' w) h‖ ≤ ‖D u w - D' u' w‖ * ‖h‖ :=
        ContinuousLinearMap.le_opNorm _ _
      have h2 : |D u w h - D' u' w h| ≤ ‖D u w - D' u' w‖ * ‖h‖ := by
        rw [← Real.norm_eq_abs]; exact h1
      have h3 : (D u w h - D' u' w h) ^ 2 ≤ (‖D u w - D' u' w‖ * ‖h‖) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
      rw [mul_pow] at h3
      exact h3
  exact (pow_le_pow_iff_left₀ (norm_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) two_ne_zero).1 hsq


/-- Joint continuity of the family of derivative operators `(y,z) ↦ kpLpD (D y) z`. -/
lemma kp7_LpD_cont [FirstCountableTopology Y] {D : Y → Phase → Phase → (Phase →L[ℝ] ℝ)}
    {C : ℝ} (hDj : Continuous (fun q : Y × Phase × Phase => D q.1 q.2.1 q.2.2))
    (hDy : ∀ y : Y, Continuous (fun p : Phase × Phase => D y p.1 p.2))
    (hC : ∀ y u w, ‖D y u w‖ ≤ C) :
    Continuous (fun q : Y × Phase => kpLpD (μ := μ) (hDy q.1) (hC q.1) q.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨y0, u0⟩
  have hqw : ∀ w : Phase, Continuous (fun q : Y × Phase =>
      ‖D q.1 q.2 w - D y0 u0 w‖ ^ 2) := fun w => by
    have h1 : Continuous (fun q : Y × Phase => D q.1 q.2 w) :=
      hDj.comp (f := fun q : Y × Phase => (q.1, q.2, w)) (by fun_prop)
    exact ((h1.sub continuous_const).norm).pow 2
  have hwq : ∀ q : Y × Phase, Continuous (fun w : Phase =>
      ‖D q.1 q.2 w - D y0 u0 w‖ ^ 2) := fun q => by
    have h1 : Continuous (fun w : Phase => D q.1 q.2 w) :=
      (hDj.comp (f := fun w : Phase => (q.1, q.2, w)) (by fun_prop))
    have h2 : Continuous (fun w : Phase => D y0 u0 w) :=
      (hDj.comp (f := fun w : Phase => (y0, u0, w)) (by fun_prop))
    exact ((h1.sub h2).norm).pow 2
  have hI : Tendsto (fun q : Y × Phase => ∫ w, ‖D q.1 q.2 w - D y0 u0 w‖ ^ 2 ∂μ)
      (𝓝 (y0, u0)) (𝓝 0) := by
    have := tendsto_integral_filter_of_dominated_convergence (μ := μ) (l := 𝓝 (y0, u0))
      (F := fun (q : Y × Phase) (w : Phase) => ‖D q.1 q.2 w - D y0 u0 w‖ ^ 2)
      (f := fun _ => (0 : ℝ))
      (fun _ => (2 * C) ^ 2)
      (Eventually.of_forall fun q => (hwq q).aestronglyMeasurable)
      (Eventually.of_forall fun (q : Y × Phase) => ae_of_all _ fun w => by
        have h1 : ‖D q.1 q.2 w - D y0 u0 w‖ ≤ 2 * C := by
          have := norm_sub_le (D q.1 q.2 w) (D y0 u0 w)
          linarith [hC q.1 q.2 w, hC y0 u0 w]
        show ‖‖D q.1 q.2 w - D y0 u0 w‖ ^ 2‖ ≤ (2 * C) ^ 2
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) h1 2)
      (integrable_const _)
      (ae_of_all _ fun w => by
        have h := (hqw w).tendsto (y0, u0)
        simpa using h)
    simpa using this
  have hsqrt : Tendsto (fun q : Y × Phase => Real.sqrt (∫ w, ‖D q.1 q.2 w - D y0 u0 w‖ ^ 2 ∂μ))
      (𝓝 (y0, u0)) (𝓝 0) := by
    have h := (Real.continuous_sqrt.tendsto 0).comp hI
    rw [Real.sqrt_zero] at h
    exact h
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun q : Y × Phase => norm_nonneg _)
    (fun q : Y × Phase => kp7_LpD_diff (μ := μ) (hDy q.1) (hDy y0) (hC q.1) (hC y0) q.2 u0)
    hsqrt

/-- The left-section derivative: `u ↦ kpSecL r u` has derivative `kpLpD` of `kpDsecL`. -/
theorem kpSecL_hasFDerivAt' {Kx : ℝ → Phase → Phase → ℝ} (hK : GlobalKernel μ Kx) (r : ℝ)
    (z : Phase) :
    HasFDerivAt (fun u => kpSecL hK r u)
      (kpLpD (μ := μ) (kpDsecL_cont (μ := μ) hK r) (kpDsecL_bound hK r) z) z :=
  kp_Lp_hasFDerivAt (G := fun u w => Kx r w u) (D := fun u w => kpDsecL (Kx := Kx) r u w)
    (hK.cont.comp (f := fun p : Phase × Phase => (r, (p.2, p.1))) (by fun_prop))
    (kpDsecL_cont hK r) (fun w u => kpDsecL_hasFDerivAt hK r w u)
    (kpDsecL_bound hK r) (fun u => kpSecL_ae hK r u) z

lemma kpDsec_joint (hK : GlobalKernel μ Kx) :
    Continuous (fun q : ℝ × Phase × Phase => kpDsec (Kx := Kx) q.1 q.2.1 q.2.2) := by
  have h1 : Continuous (fun q : ℝ × Phase × Phase =>
      fderiv ℝ (fun x : Phase × Phase => Kx q.1 x.1 x.2) (q.2.1, q.2.2)) :=
    hK.dcont.comp (f := fun q : ℝ × Phase × Phase => (q.1, (q.2.1, q.2.2))) (by fun_prop)
  exact h1.clm_comp continuous_const

lemma kpDsecL_joint (hK : GlobalKernel μ Kx) :
    Continuous (fun q : ℝ × Phase × Phase => kpDsecL (Kx := Kx) q.1 q.2.1 q.2.2) := by
  have h1 : Continuous (fun q : ℝ × Phase × Phase =>
      fderiv ℝ (fun x : Phase × Phase => Kx q.1 x.1 x.2) (q.2.2, q.2.1)) :=
    hK.dcont.comp (f := fun q : ℝ × Phase × Phase => (q.1, (q.2.2, q.2.1))) (by fun_prop)
  exact h1.clm_comp continuous_const

/-- Joint continuity of `(r,z) ↦ fderiv (z ↦ kpSec r z) z`. -/
lemma kpSec_fderiv_cont (hK : GlobalKernel μ Kx) :
    Continuous (fun p : ℝ × Phase => fderiv ℝ (fun z => kpSec hK p.1 z) p.2) := by
  refine (kp7_LpD_cont (μ := μ) (D := fun r u w => kpDsec (Kx := Kx) r u w)
    (kpDsec_joint hK) (fun r => kpDsec_cont hK r) (fun r u w => kpDsec_bound hK r u w)).congr
    fun q => ?_
  exact ((kpSec_hasFDerivAt hK q.1 q.2).fderiv).symm

/-- Joint continuity of `(r,z) ↦ fderiv (z ↦ kpSecL r z) z`. -/
lemma kpSecL_fderiv_cont (hK : GlobalKernel μ Kx) :
    Continuous (fun p : ℝ × Phase => fderiv ℝ (fun z => kpSecL hK p.1 z) p.2) := by
  refine (kp7_LpD_cont (μ := μ) (D := fun r u w => kpDsecL (Kx := Kx) r u w)
    (kpDsecL_joint hK) (fun r => kpDsecL_cont hK r) (fun r u w => kpDsecL_bound hK r u w)).congr
    fun q => ?_
  exact ((kpSecL_hasFDerivAt' hK q.1 q.2).fderiv).symm


lemma kp7_LpD_opnorm {D : Phase → Phase → (Phase →L[ℝ] ℝ)}
    (hDc : Continuous (fun p : Phase × Phase => D p.1 p.2)) {C : ℝ}
    (hC : ∀ u w, ‖D u w‖ ≤ C) (z : Phase) : ‖kpLpD (μ := μ) hDc hC z‖ ≤ C :=
  ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans (hC z z))
    (fun h => kpLpD_bound hDc hC z h)

/-- Derivative of `u ↦ kpB r r' u` in the phase pair. -/
noncomputable def kpBd (hK : GlobalKernel μ Kx) (Tx : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ))
    (r r' : ℝ) (x : Phase × Phase) : Phase × Phase →L[ℝ] ℝ :=
  (innerSL ℝ (pr_U Tx r r' (kpSecL hK r' x.2))).comp
      ((kpLpD (μ := μ) (kpDsec_cont hK r) (kpDsec_bound hK r) x.1).comp
        (ContinuousLinearMap.fst ℝ Phase Phase)) +
  (innerSL ℝ (kpSec hK r x.1)).comp
      ((pr_U Tx r r').comp
        ((kpLpD (μ := μ) (kpDsecL_cont hK r') (kpDsecL_bound hK r') x.2).comp
          (ContinuousLinearMap.snd ℝ Phase Phase)))

theorem kpB_hasFDerivAt (hK : GlobalKernel μ Kx) (Tx : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ))
    (r r' : ℝ) (x : Phase × Phase) :
    HasFDerivAt (fun y : Phase × Phase => kpB hK Tx r r' y.1 y.2) (kpBd hK Tx r r' x) x := by
  have hf : HasFDerivAt (fun y : Phase × Phase => kpSec hK r y.1)
      ((kpLpD (μ := μ) (kpDsec_cont hK r) (kpDsec_bound hK r) x.1).comp
        (ContinuousLinearMap.fst ℝ Phase Phase)) x :=
    (kpSec_hasFDerivAt hK r x.1).comp x hasFDerivAt_fst
  have hg : HasFDerivAt (fun y : Phase × Phase => pr_U Tx r r' (kpSecL hK r' y.2))
      ((pr_U Tx r r').comp
        ((kpLpD (μ := μ) (kpDsecL_cont hK r') (kpDsecL_bound hK r') x.2).comp
          (ContinuousLinearMap.snd ℝ Phase Phase))) x :=
    (ContinuousLinearMap.hasFDerivAt (pr_U Tx r r')).comp x
      ((kpSecL_hasFDerivAt' hK r' x.2).comp x hasFDerivAt_snd)
  refine (hf.inner ℝ hg).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v => ?_
  simp [kpBd, fderivInnerCLM_apply]
  rw [add_comm]
  congr 1
  exact real_inner_comm _ _



/-- Joint continuity of the phase derivative `(r,r',x) ↦ kpBd r r' x`. -/
lemma kpBd_continuous (hK : GlobalKernel μ Kx) {Tx : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)}
    (hTc : Continuous Tx) {M : ℝ} (hM : ∀ r, ‖Tx r‖ ≤ M) :
    Continuous (fun p : ℝ × ℝ × (Phase × Phase) => kpBd hK Tx p.1 p.2.1 p.2.2) := by
  have hU : Continuous (fun p : ℝ × ℝ × (Phase × Phase) => pr_U Tx p.1 p.2.1) :=
    (kp_pr_U_cont hTc hM).comp (f := fun p : ℝ × ℝ × (Phase × Phase) => (p.1, p.2.1))
      (by fun_prop)
  have hL : Continuous (fun p : ℝ × ℝ × (Phase × Phase) => kpSecL hK p.2.1 p.2.2.2) :=
    (kpSecL_cont hK).comp (f := fun p : ℝ × ℝ × (Phase × Phase) => (p.2.1, p.2.2.2))
      (by fun_prop)
  have hS : Continuous (fun p : ℝ × ℝ × (Phase × Phase) => kpSec hK p.1 p.2.2.1) :=
    (kp_sec_cont hK).comp (f := fun p : ℝ × ℝ × (Phase × Phase) => (p.1, p.2.2.1)) (by fun_prop)
  have hD : Continuous (fun p : ℝ × ℝ × (Phase × Phase) =>
      kpLpD (μ := μ) (kpDsec_cont hK p.1) (kpDsec_bound hK p.1) p.2.2.1) :=
    (kp7_LpD_cont (μ := μ) (Y := ℝ) (D := fun r u w => kpDsec (Kx := Kx) r u w)
      (kpDsec_joint hK) (fun r => kpDsec_cont hK r)
      (fun r u w => kpDsec_bound hK r u w)).comp
      (f := fun p : ℝ × ℝ × (Phase × Phase) => (p.1, p.2.2.1)) (by fun_prop)
  have hDL : Continuous (fun p : ℝ × ℝ × (Phase × Phase) =>
      kpLpD (μ := μ) (kpDsecL_cont hK p.2.1) (kpDsecL_bound hK p.2.1) p.2.2.2) :=
    (kp7_LpD_cont (μ := μ) (Y := ℝ) (D := fun r u w => kpDsecL (Kx := Kx) r u w)
      (kpDsecL_joint hK) (fun r => kpDsecL_cont hK r)
      (fun r u w => kpDsecL_bound hK r u w)).comp
      (f := fun p : ℝ × ℝ × (Phase × Phase) => (p.2.1, p.2.2.2)) (by fun_prop)
  have h1 : Continuous (fun p : ℝ × ℝ × (Phase × Phase) =>
      (innerSL ℝ (pr_U Tx p.1 p.2.1 (kpSecL hK p.2.1 p.2.2.2))).comp
        ((kpLpD (μ := μ) (kpDsec_cont hK p.1) (kpDsec_bound hK p.1) p.2.2.1).comp
          (ContinuousLinearMap.fst ℝ Phase Phase))) :=
    ((innerSL ℝ).continuous.comp (hU.clm_apply hL)).clm_comp
      (hD.clm_comp continuous_const)
  have h2 : Continuous (fun p : ℝ × ℝ × (Phase × Phase) =>
      (innerSL ℝ (kpSec hK p.1 p.2.2.1)).comp
        ((pr_U Tx p.1 p.2.1).comp
          ((kpLpD (μ := μ) (kpDsecL_cont hK p.2.1) (kpDsecL_bound hK p.2.1) p.2.2.2).comp
            (ContinuousLinearMap.snd ℝ Phase Phase)))) :=
    ((innerSL ℝ).continuous.comp hS).clm_comp (hU.clm_comp (hDL.clm_comp continuous_const))
  exact h1.add h2

/-- Norm bound for the phase derivative of `kpB`. -/
lemma kpBd_norm_le (hK : GlobalKernel μ Kx) {Tx : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)}
    (hTc : Continuous Tx) {M : ℝ} (hM : ∀ r, ‖Tx r‖ ≤ M) (r r' : ℝ) (x : Phase × Phase) :
    ‖kpBd hK Tx r r' x‖ ≤
      (‖(1 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)‖ * Real.exp (M * |r - r'|) * hK.bd.choose) *
        (hK.dbd.choose * ‖(ContinuousLinearMap.inl ℝ Phase Phase : Phase →L[ℝ] Phase × Phase)‖)
      + hK.bd.choose * ((‖(1 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)‖ * Real.exp (M * |r - r'|)) *
        (hK.dbd.choose * ‖(ContinuousLinearMap.inr ℝ Phase Phase : Phase →L[ℝ] Phase × Phase)‖)) := by
  obtain ⟨hC0, hC⟩ := hK.bd.choose_spec
  have hE : 0 ≤ ‖(1 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)‖ * Real.exp (M * |r - r'|) := by positivity
  have hU : ‖pr_U Tx r r'‖ ≤ ‖(1 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)‖ * Real.exp (M * |r - r'|) :=
    RieszChaos.ProofsB.pr_U_norm_le hTc hM r' r
  have hb : ‖pr_U Tx r r' (kpSecL hK r' x.2)‖ ≤
      (‖(1 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)‖ * Real.exp (M * |r - r'|)) * hK.bd.choose :=
    (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul hU
      (kpSecL_norm_le hK hC0 hC r' x.2) (norm_nonneg _) hE)
  have hs : ‖kpSec hK r x.1‖ ≤ hK.bd.choose := kpSec_norm_le hK hC0 hC r x.1
  have hf : ‖(kpLpD (μ := μ) (kpDsec_cont hK r) (kpDsec_bound hK r) x.1).comp
      (ContinuousLinearMap.fst ℝ Phase Phase)‖ ≤ hK.dbd.choose *
        ‖(ContinuousLinearMap.inl ℝ Phase Phase : Phase →L[ℝ] Phase × Phase)‖ :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans (by
      have := mul_le_mul (kp7_LpD_opnorm (μ := μ) (kpDsec_cont hK r) (kpDsec_bound hK r) x.1)
        (ContinuousLinearMap.norm_fst_le (𝕜 := ℝ) (E := Phase) (F := Phase)) (norm_nonneg _)
        (mul_nonneg hK.dbd.choose_spec.1 (norm_nonneg _))
      simpa using this)
  have hg : ‖(kpLpD (μ := μ) (kpDsecL_cont hK r') (kpDsecL_bound hK r') x.2).comp
      (ContinuousLinearMap.snd ℝ Phase Phase)‖ ≤ hK.dbd.choose *
        ‖(ContinuousLinearMap.inr ℝ Phase Phase : Phase →L[ℝ] Phase × Phase)‖ :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans (by
      have := mul_le_mul (kp7_LpD_opnorm (μ := μ) (kpDsecL_cont hK r') (kpDsecL_bound hK r') x.2)
        (ContinuousLinearMap.norm_snd_le (𝕜 := ℝ) (E := Phase) (F := Phase)) (norm_nonneg _)
        (mul_nonneg hK.dbd.choose_spec.1 (norm_nonneg _))
      simpa using this)
  have hgU : ‖(pr_U Tx r r').comp ((kpLpD (μ := μ) (kpDsecL_cont hK r') (kpDsecL_bound hK r')
      x.2).comp (ContinuousLinearMap.snd ℝ Phase Phase))‖ ≤
      (‖(1 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)‖ * Real.exp (M * |r - r'|)) * (hK.dbd.choose *
        ‖(ContinuousLinearMap.inr ℝ Phase Phase : Phase →L[ℝ] Phase × Phase)‖) :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul hU hg (norm_nonneg _) hE)
  unfold kpBd
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    rw [innerSL_apply_norm]
    exact mul_le_mul hb hf (norm_nonneg _) (mul_nonneg hE hC0)
  · refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    rw [innerSL_apply_norm]
    exact mul_le_mul hs hgU (norm_nonneg _) hC0

end Sections

end RieszChaos.Proofs

end
