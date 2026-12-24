module

public import RieszChaos.Proofs.KernelP9b

/-!
# The kernel of `P_R` (step 2): adjoints and compositions of integral operators
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped InnerProduct InnerProductSpace

namespace RieszChaos.Proofs

variable {μ : Measure Phase} [IsProbabilityMeasure μ] {Kx : ℝ → Phase → Phase → ℝ}

/-- The adjoint of an integral operator is represented by the transposed kernel. -/
lemma kp10_adjoint_rep {K : Phase → Phase → ℝ}
    (hKc : Continuous (fun p : Phase × Phase => K p.1 p.2)) {B : ℝ}
    (hB : ∀ x y, |K x y| ≤ B) {T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ}
    (hT : RepresentsIntegralOperator K T) (g : Lp ℝ 2 μ) :
    ∀ᵐ y ∂μ, ((ContinuousLinearMap.adjoint T g : Lp ℝ 2 μ) : Phase → ℝ) y = ∫ x, K x y * (g : Phase → ℝ) x ∂μ := by
  have hgi : Integrable (g : Phase → ℝ) μ := (Lp.memLp g).integrable one_le_two
  have hKx : ∀ y, Continuous (fun x => K x y) := fun y =>
    hKc.comp (continuous_id.prodMk continuous_const)
  have hKy : ∀ x, Continuous (fun y => K x y) := fun x =>
    hKc.comp (continuous_const.prodMk continuous_id)
  have hbd : ∀ x y, ‖K x y‖ ≤ B := fun x y => by rw [Real.norm_eq_abs]; exact hB x y
  set G : Phase → ℝ := fun y => ∫ x, K x y * (g : Phase → ℝ) x ∂μ with hGdef
  have hGc : Continuous G := by
    refine continuous_of_dominated (bound := fun x => B * ‖(g : Phase → ℝ) x‖) ?_ ?_
      (hgi.norm.const_mul B) ?_
    · intro y
      exact (hKx y).aestronglyMeasurable.mul (Lp.aestronglyMeasurable g)
    · intro y
      refine ae_of_all _ fun x => ?_
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hbd x y) (norm_nonneg _)
    · exact ae_of_all _ fun x => (hKy x).mul continuous_const
  have hGbd : ∀ y, ‖G y‖ ≤ ∫ x, B * ‖(g : Phase → ℝ) x‖ ∂μ := fun y =>
    norm_integral_le_of_norm_le (hgi.norm.const_mul B) (ae_of_all _ fun x => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hbd x y) (norm_nonneg _))
  have hG : MemLp G 2 μ := MemLp.of_bound hGc.aestronglyMeasurable _ (ae_of_all _ hGbd)
  have hEq : ContinuousLinearMap.adjoint T g = hG.toLp G := by
    apply ext_inner_left ℝ
    intro h
    have hhi : Integrable (h : Phase → ℝ) μ := (Lp.memLp h).integrable one_le_two
    have hint : Integrable
        (fun p : Phase × Phase => K p.1 p.2 * (h : Phase → ℝ) p.2 * (g : Phase → ℝ) p.1) (μ.prod μ) := by
      refine Integrable.mono' ((hgi.norm.mul_prod hhi.norm).const_mul B)
        (((hKc.aestronglyMeasurable.mul ((Lp.aestronglyMeasurable h).comp_quasiMeasurePreserving
          (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ)))).mul
          ((Lp.aestronglyMeasurable g).comp_quasiMeasurePreserving
          (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := μ))))) (ae_of_all _ fun p => ?_)
      have hk := hbd p.1 p.2
      have hnn : 0 ≤ ‖(g : Phase → ℝ) p.1‖ * ‖(h : Phase → ℝ) p.2‖ :=
        mul_nonneg (norm_nonneg _) (norm_nonneg _)
      rw [norm_mul, norm_mul]
      calc ‖K p.1 p.2‖ * ‖(h : Phase → ℝ) p.2‖ * ‖(g : Phase → ℝ) p.1‖
          = ‖K p.1 p.2‖ * (‖(g : Phase → ℝ) p.1‖ * ‖(h : Phase → ℝ) p.2‖) := by ring
        _ ≤ B * (‖(g : Phase → ℝ) p.1‖ * ‖(h : Phase → ℝ) p.2‖) :=
          mul_le_mul_of_nonneg_right hk hnn
    rw [ContinuousLinearMap.adjoint_inner_right T h g, L2.inner_def, L2.inner_def]
    have step1 : ∫ x, inner ℝ (((T h : Lp ℝ 2 μ) : Phase → ℝ) x) ((g : Phase → ℝ) x) ∂μ
        = ∫ x, (∫ y, K x y * (h : Phase → ℝ) y ∂μ) * (g : Phase → ℝ) x ∂μ := by
      apply MeasureTheory.integral_congr_ae
      filter_upwards [hT h] with x hx
      rw [hx]
      simp only [RCLike.inner_apply, conj_trivial]
      ring
    have step2 : ∫ x, (∫ y, K x y * (h : Phase → ℝ) y ∂μ) * (g : Phase → ℝ) x ∂μ
        = ∫ y, (h : Phase → ℝ) y * G y ∂μ := by
      calc ∫ x, (∫ y, K x y * (h : Phase → ℝ) y ∂μ) * (g : Phase → ℝ) x ∂μ
          = ∫ x, ∫ y, K x y * (h : Phase → ℝ) y * (g : Phase → ℝ) x ∂μ ∂μ := by
            apply MeasureTheory.integral_congr_ae
            filter_upwards with x
            rw [integral_mul_const]
        _ = ∫ y, ∫ x, K x y * (h : Phase → ℝ) y * (g : Phase → ℝ) x ∂μ ∂μ :=
            integral_integral_swap hint
        _ = ∫ y, (h : Phase → ℝ) y * G y ∂μ := by
            apply MeasureTheory.integral_congr_ae
            filter_upwards with y
            show _ = (h : Phase → ℝ) y * ∫ x, K x y * (g : Phase → ℝ) x ∂μ
            rw [← integral_const_mul]
            apply MeasureTheory.integral_congr_ae
            filter_upwards with x
            ring
    rw [step1, step2]
    apply MeasureTheory.integral_congr_ae
    filter_upwards [MemLp.coeFn_toLp hG] with y hy
    rw [hy]
    simp only [RCLike.inner_apply, conj_trivial]
    ring
  filter_upwards [MemLp.coeFn_toLp hG] with y hy
  rw [hEq]
  exact hy

/-- `(1 + C)† g = g + C† g`. -/
lemma kp10_adjoint_add (C : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) (g : Lp ℝ 2 μ) :
    ContinuousLinearMap.adjoint (1 + C) g = g + ContinuousLinearMap.adjoint C g := by
  apply ext_inner_left ℝ
  intro v
  have hadd : ∀ x : Lp ℝ 2 μ, (1 + C) x = x + C x := fun x => rfl
  rw [ContinuousLinearMap.adjoint_inner_right, hadd, inner_add_left, inner_add_right,
    ContinuousLinearMap.adjoint_inner_right]

/-- The kernel `kpC t s` is jointly continuous in the phase variables. -/
lemma kp10_kpC_cont (hK : GlobalKernel μ Kx) {Tx : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)}
    (hTc : Continuous Tx) {M : ℝ} (hM : ∀ r, ‖Tx r‖ ≤ M) (t s : ℝ) :
    Continuous (fun p : Phase × Phase => kpC hK Tx t s p.1 p.2) :=
  (kpC_continuous hK hTc hM).comp (f := fun p : Phase × Phase => (t, s, p.1, p.2))
    (by fun_prop)

/-- Uniform bound of `kpC t s` for fixed times. -/
lemma kp10_kpC_bdd (hK : GlobalKernel μ Kx) {Tx : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)}
    (hTc : Continuous Tx) {M : ℝ} (hM : ∀ r, ‖Tx r‖ ≤ M) (t s : ℝ) :
    ∃ B : ℝ, ∀ z z' : Phase, |kpC hK Tx t s z z'| ≤ B := by
  obtain ⟨Bk, hBk0, hBk⟩ := kp9_kpB_bound hK hTc hM s t
  obtain ⟨CK, hCK0, hCK⟩ := hK.bd
  refine ⟨CK * |t - s| + (Bk * |t - s|) * |t - s|, fun z z' => ?_⟩
  have h1 : |∫ r in s..t, Kx r z z'| ≤ CK * |t - s| := by
    rw [← Real.norm_eq_abs]
    exact intervalIntegral.norm_integral_le_of_norm_le_const
      (fun r _ => by rw [Real.norm_eq_abs]; exact hCK r z z')
  have h2 : |∫ r in s..t, kp9I hK Tx s z r z'| ≤ (Bk * |t - s|) * |t - s| := by
    rw [← Real.norm_eq_abs]
    exact intervalIntegral.norm_integral_le_of_norm_le_const
      (fun r hr => by
        rw [Real.norm_eq_abs]
        exact kp9I_bound hK hTc hM hBk0 hBk (uIoc_subset_uIcc hr) z z')
  show |-(∫ r in s..t, Kx r z z') + ∫ r in s..t, kp9I hK Tx s z r z'| ≤ _
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg]
  linarith

/-- The kernel of `P_R`, from `c = kpC`: `P = -(c + cᵀ + cᵀ c)`. -/
noncomputable def kp10P (hK : GlobalKernel μ Kx) (Tx : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ))
    (s t : ℝ) (z z' : Phase) : ℝ :=
  -(kpC hK Tx t s z z' + kpC hK Tx t s z' z
    + ∫ w, kpC hK Tx t s w z * kpC hK Tx t s w z' ∂μ)

/-- The composed kernel `∫ c(w,z) c(w,z') dμ(w)` is continuous and bounded in `(z,z')`. -/
lemma kp10_I_props (hK : GlobalKernel μ Kx) {Tx : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)}
    (hTc : Continuous Tx) {M : ℝ} (hM : ∀ r, ‖Tx r‖ ≤ M) (t s : ℝ) :
    (∃ B : ℝ, ∀ z z' : Phase, |∫ w, kpC hK Tx t s w z * kpC hK Tx t s w z' ∂μ| ≤ B) ∧
      Continuous (fun p : Phase × Phase => ∫ w, kpC hK Tx t s w p.1 * kpC hK Tx t s w p.2 ∂μ) := by
  obtain ⟨B, hB⟩ := kp10_kpC_bdd hK hTc hM t s
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 0)
  have hc := kp10_kpC_cont hK hTc hM t s
  have hcw : ∀ z : Phase, Continuous (fun w => kpC hK Tx t s w z) := fun z =>
    hc.comp (f := fun w => (w, z)) (by fun_prop)
  refine ⟨⟨B * B, fun z z' => ?_⟩, ?_⟩
  · rw [← Real.norm_eq_abs]
    have h := MeasureTheory.norm_integral_le_of_norm_le_const (μ := μ)
      (f := fun w => kpC hK Tx t s w z * kpC hK Tx t s w z') (C := B * B)
      (ae_of_all _ fun w => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hB w z) (hB w z') (abs_nonneg _) hB0)
    simpa [measure_univ] using h
  · refine continuous_of_dominated (bound := fun _ => B * B) (fun p => ?_) (fun p => ?_)
      (integrable_const _) (ae_of_all _ fun w => ?_)
    · exact ((hcw p.1).mul (hcw p.2)).aestronglyMeasurable
    · exact ae_of_all _ fun w => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hB w p.1) (hB w p.2) (abs_nonneg _) hB0
    · exact (hc.comp (f := fun p : Phase × Phase => (w, p.1)) (by fun_prop)).mul
        (hc.comp (f := fun p : Phase × Phase => (w, p.2)) (by fun_prop))

/-- Integrability of `z' ↦ X z' * φ z'` for a bounded continuous `X`. -/
lemma kp10_int_right {X : Phase → ℝ} (hX : Continuous X) {C : ℝ} (hC : ∀ w, |X w| ≤ C)
    (φ : Lp ℝ 2 μ) : Integrable (fun w => X w * (φ : Phase → ℝ) w) μ := by
  refine Integrable.mono' (((Lp.memLp φ).integrable one_le_two).norm.const_mul C)
    (hX.aestronglyMeasurable.mul (Lp.aestronglyMeasurable φ)) (ae_of_all _ fun w => ?_)
  rw [norm_mul, Real.norm_eq_abs (X w)]
  exact mul_le_mul_of_nonneg_right (hC w) (norm_nonneg _)

/-- Fubini for the composed kernel: `∫ w c(w,z) ∫ c(w,z') φ(z') = ∫ (∫ c(w,z)c(w,z')) φ(z')`. -/
lemma kp10_swap (hK : GlobalKernel μ Kx) {Tx : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)}
    (hTc : Continuous Tx) {M : ℝ} (hM : ∀ r, ‖Tx r‖ ≤ M) (t s : ℝ) (z : Phase)
    (φ : Lp ℝ 2 μ) :
    ∫ w, kpC hK Tx t s w z * (∫ z', kpC hK Tx t s w z' * (φ : Phase → ℝ) z' ∂μ) ∂μ
      = ∫ z', (∫ w, kpC hK Tx t s w z * kpC hK Tx t s w z' ∂μ) * (φ : Phase → ℝ) z' ∂μ := by
  obtain ⟨B, hB⟩ := kp10_kpC_bdd hK hTc hM t s
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 0)
  have hKc := kp10_kpC_cont hK hTc hM t s
  have hφi : Integrable (φ : Phase → ℝ) μ := (Lp.memLp φ).integrable one_le_two
  have hint : Integrable (fun p : Phase × Phase =>
      kpC hK Tx t s p.1 z * (kpC hK Tx t s p.1 p.2 * (φ : Phase → ℝ) p.2)) (μ.prod μ) := by
    refine Integrable.mono'
      ((((integrable_const (1 : ℝ)).mul_prod hφi.norm).const_mul (B * B)) : Integrable
        (fun p : Phase × Phase => (B * B) * (1 * ‖(φ : Phase → ℝ) p.2‖)) (μ.prod μ)) ?_ ?_
    · have hc1 : Continuous (fun p : Phase × Phase => kpC hK Tx t s p.1 z) :=
        hKc.comp (f := fun p : Phase × Phase => (p.1, z)) (by fun_prop)
      exact hc1.aestronglyMeasurable.mul (hKc.aestronglyMeasurable.mul
        ((Lp.aestronglyMeasurable φ).comp_quasiMeasurePreserving
          (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ))))
    · refine ae_of_all _ fun p => ?_
      have h1 := hB p.1 z
      have h2 := hB p.1 p.2
      simp only [norm_mul, Real.norm_eq_abs, one_mul]
      calc |kpC hK Tx t s p.1 z| * (|kpC hK Tx t s p.1 p.2| * |(φ : Phase → ℝ) p.2|)
          ≤ B * (B * |(φ : Phase → ℝ) p.2|) :=
            mul_le_mul h1 (mul_le_mul_of_nonneg_right h2 (abs_nonneg _))
              (by positivity) hB0
        _ = B * B * |(φ : Phase → ℝ) p.2| := by ring
  calc ∫ w, kpC hK Tx t s w z * (∫ z', kpC hK Tx t s w z' * (φ : Phase → ℝ) z' ∂μ) ∂μ
      = ∫ w, ∫ z', kpC hK Tx t s w z * (kpC hK Tx t s w z' * (φ : Phase → ℝ) z') ∂μ ∂μ := by
        congr 1
        funext w
        rw [integral_const_mul]
    _ = ∫ z', ∫ w, kpC hK Tx t s w z * (kpC hK Tx t s w z' * (φ : Phase → ℝ) z') ∂μ ∂μ :=
        integral_integral_swap hint
    _ = ∫ z', (∫ w, kpC hK Tx t s w z * kpC hK Tx t s w z' ∂μ) * (φ : Phase → ℝ) z' ∂μ := by
        congr 1
        funext z'
        rw [← integral_mul_const]
        congr 1
        funext w
        ring

/-- **Step 2 (representation).** The kernel `kp10P` represents `P_R = 1 - U† U`. -/
theorem kp10_represents (hK : GlobalKernel μ Kx) {Tx : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)}
    (hTc : Continuous Tx) {M : ℝ} (hM : ∀ r, ‖Tx r‖ ≤ M)
    (hR : ∀ r, RepresentsIntegralOperator (Kx r) (Tx r)) (s t : ℝ) :
    RepresentsIntegralOperator (kp10P hK Tx s t)
      (P_R (fun a b => pr_U Tx a b) s t) := by
  intro φ
  obtain ⟨B, hB⟩ := kp10_kpC_bdd hK hTc hM t s
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 0)
  have hKc := kp10_kpC_cont hK hTc hM t s
  set C : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ := pr_U Tx t s - 1 with hCdef
  have hU : pr_U Tx t s = 1 + C := by rw [hCdef]; abel
  have hrep : RepresentsIntegralOperator (kpC hK Tx t s) C := kpC_represents hK hTc hM hR t s
  have hadd : ∀ x : Lp ℝ 2 μ, (1 + C) x = x + C x := fun x => rfl
  have hPeq : P_R (fun a b => pr_U Tx a b) s t φ
      = -(C φ + ContinuousLinearMap.adjoint C φ + ContinuousLinearMap.adjoint C (C φ)) := by
    show φ - ContinuousLinearMap.adjoint (pr_U Tx t s) (pr_U Tx t s φ) = _
    rw [hU, kp10_adjoint_add, hadd, map_add]
    abel
  have h1 : ∀ᵐ z ∂μ, ((C φ : Lp ℝ 2 μ) : Phase → ℝ) z = ∫ z', kpC hK Tx t s z z' * (φ : Phase → ℝ) z' ∂μ :=
    hrep φ
  have h2 : ∀ᵐ z ∂μ, ((ContinuousLinearMap.adjoint C φ : Lp ℝ 2 μ) : Phase → ℝ) z
      = ∫ z', kpC hK Tx t s z' z * (φ : Phase → ℝ) z' ∂μ :=
    kp10_adjoint_rep (K := kpC hK Tx t s) hKc (B := B) hB hrep φ
  have h3 : ∀ᵐ z ∂μ, ((ContinuousLinearMap.adjoint C (C φ) : Lp ℝ 2 μ) : Phase → ℝ) z
      = ∫ z', (∫ w, kpC hK Tx t s w z * kpC hK Tx t s w z' ∂μ) * (φ : Phase → ℝ) z' ∂μ := by
    have h3a := kp10_adjoint_rep (K := kpC hK Tx t s) hKc (B := B) hB hrep (C φ)
    filter_upwards [h3a] with z hz
    rw [hz]
    have hcongr : ∫ w, kpC hK Tx t s w z * ((C φ : Lp ℝ 2 μ) : Phase → ℝ) w ∂μ
        = ∫ w, kpC hK Tx t s w z * ∫ z', kpC hK Tx t s w z' * (φ : Phase → ℝ) z' ∂μ ∂μ := by
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards [h1] with w hw
      rw [hw]
    rw [hcongr, kp10_swap hK hTc hM t s z φ]
  -- the three terms, as functions of `z'`
  have hc1 : ∀ z : Phase, Integrable (fun z' => kpC hK Tx t s z z' * (φ : Phase → ℝ) z') μ :=
    fun z => kp10_int_right (hKc.comp (f := fun z' : Phase => (z, z')) (by fun_prop)) (hB z) φ
  have hc2 : ∀ z : Phase, Integrable (fun z' => kpC hK Tx t s z' z * (φ : Phase → ℝ) z') μ :=
    fun z => kp10_int_right (hKc.comp (f := fun z' : Phase => (z', z)) (by fun_prop))
      (fun w => hB w z) φ
  have hIc := (kp10_I_props hK hTc hM t s).2
  obtain ⟨BI, hBI⟩ := (kp10_I_props hK hTc hM t s).1
  have hc3 : ∀ z : Phase, Integrable
      (fun z' => (∫ w, kpC hK Tx t s w z * kpC hK Tx t s w z' ∂μ) * (φ : Phase → ℝ) z') μ :=
    fun z => kp10_int_right
      (hIc.comp (f := fun z' : Phase => (z, z')) (by fun_prop)) (fun z' => hBI z z') φ
  have hsplit : ∀ z : Phase, ∫ z', kp10P hK Tx s t z z' * (φ : Phase → ℝ) z' ∂μ
      = -((∫ z', kpC hK Tx t s z z' * (φ : Phase → ℝ) z' ∂μ)
        + (∫ z', kpC hK Tx t s z' z * (φ : Phase → ℝ) z' ∂μ)
        + ∫ z', (∫ w, kpC hK Tx t s w z * kpC hK Tx t s w z' ∂μ) * (φ : Phase → ℝ) z' ∂μ) := by
    intro z
    have e : (fun z' => kp10P hK Tx s t z z' * (φ : Phase → ℝ) z') = fun z' =>
        -((kpC hK Tx t s z z' * (φ : Phase → ℝ) z' + kpC hK Tx t s z' z * (φ : Phase → ℝ) z')
          + (∫ w, kpC hK Tx t s w z * kpC hK Tx t s w z' ∂μ) * (φ : Phase → ℝ) z') := by
      funext z'
      unfold kp10P
      ring
    have hi12 : Integrable (fun z' => kpC hK Tx t s z z' * (φ : Phase → ℝ) z'
        + kpC hK Tx t s z' z * (φ : Phase → ℝ) z') μ := (hc1 z).add (hc2 z)
    rw [e, MeasureTheory.integral_neg, MeasureTheory.integral_add hi12 (hc3 z),
      MeasureTheory.integral_add (hc1 z) (hc2 z)]
  -- assemble
  filter_upwards [Lp.coeFn_neg (C φ + ContinuousLinearMap.adjoint C φ
      + ContinuousLinearMap.adjoint C (C φ)), Lp.coeFn_add (C φ + ContinuousLinearMap.adjoint C φ)
      (ContinuousLinearMap.adjoint C (C φ)), Lp.coeFn_add (C φ) (ContinuousLinearMap.adjoint C φ),
    h1, h2, h3] with z hneg hadd2 hadd1 hz1 hz2 hz3
  rw [hPeq, hneg, Pi.neg_apply, hadd2]
  simp only [Pi.add_apply]
  rw [hadd1]
  simp only [Pi.add_apply]
  rw [hz1, hz2, hz3, hsplit z]

end RieszChaos.Proofs

end
