module

public import RieszChaos.ProofsB.SoftReverse.SdxL2b

/-! # Bounded phase derivative of `P` from a kernel of the propagator (prefix `sdx_`)

Discharges the hypothesis `hPD` of `sdx_grad_increment`: `P t t'` is the kernel of
`1 - U_{t',t}† U_{t',t}`, so it is Lipschitz if a continuous bounded Lipschitz kernel `Y` of `U_{t',t} - 1` exists. -/

set_option linter.unusedSectionVars false

@[expose] public section

open MeasureTheory Set
open scoped InnerProduct InnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB.M6

variable {μ : Measure Phase} [IsProbabilityMeasure μ]

/-- `P t t'` has a bounded phase derivative as soon as `U_{t',t} - 1` has a continuous bounded kernel with
bounded derivative. -/
theorem sdx_P_dbd {C' d T : ℝ} {W : ℝ → Phase → Phase → ℝ} [μ.IsOpenPosMeasure]
    (O : SdyOps C' d T μ W) {t t' : ℝ} (ht : t ∈ softTimeInterval T)
    (ht' : t' ∈ softTimeInterval T)
    (Y : Phase → Phase → ℝ) (hYC1 : ContDiff ℝ 1 (fun p : Phase × Phase => Y p.1 p.2))
    (hYb : ∃ B : ℝ, ∀ z z', |Y z z'| ≤ B)
    (hYD : ∃ D : ℝ, ∀ p : Phase × Phase, ‖fderiv ℝ (fun p : Phase × Phase => Y p.1 p.2) p‖ ≤ D)
    (hY : RepresentsIntegralOperator Y (O.U t' t - 1)) :
    ∃ D : ℝ, ∀ p : Phase × Phase,
      ‖fderiv ℝ (fun p : Phase × Phase => O.P t t' p.1 p.2) p‖ ≤ D := by
  obtain ⟨B, hB⟩ := hYb
  obtain ⟨D, hD⟩ := hYD
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 0)
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD 0)
  have hYc : Continuous (fun p : Phase × Phase => Y p.1 p.2) := hYC1.continuous
  have hYtc : Continuous (fun p : Phase × Phase => transposedKernel Y p.1 p.2) := sdx_tk_cont hYc
  have hYtb : ∀ z z', |transposedKernel Y z z'| ≤ B := fun z z' => hB z' z
  obtain ⟨hMc, hMb⟩ := sdx_kc_props (μ := μ) hYtc hYc hYtb hB
  set M : Phase → Phase → ℝ := kernelComposition μ (transposedKernel Y) Y with hMdef
  -- kernel representation of `1 - A†A`, `A = 1 + Cop`
  set Cop := O.U t' t - 1 with hCop
  have hschur : IsSchurKernel μ Y := sdx_schur hYc hB
  have hAd : RepresentsIntegralOperator (transposedKernel Y) (Cop†) :=
    representsIntegralOperator_adjoint hschur hY
  have hMr : RepresentsIntegralOperator M (Cop† * Cop) :=
    representsIntegralOperator_kernelComposition (P := transposedKernel Y) (Q := Y)
      hYtc.measurable hYc.measurable hB0 hB0 hYtb hB hAd hY
  obtain ⟨h1c, h1b⟩ := sdx_sum_props (K1 := Y) (K2 := transposedKernel Y) hYc hYtc hB hYtb
  have h1r := representsIntegralOperator_add (K1 := Y) (K2 := transposedKernel Y) hY hAd
    (sdx_int_ok hYc hB) (sdx_int_ok hYtc hYtb)
  obtain ⟨h2c, h2b⟩ := sdx_sum_props (K1 := fun z z' => Y z z' + transposedKernel Y z z') (K2 := M)
    h1c hMc h1b hMb
  have h2r := representsIntegralOperator_add (K1 := fun z z' => Y z z' + transposedKernel Y z z')
    (K2 := M) h1r hMr (sdx_int_ok (K := fun z z' => Y z z' + transposedKernel Y z z') h1c h1b)
    (sdx_int_ok hMc hMb)
  have hPc : Continuous (fun p : Phase × Phase => O.P t t' p.1 p.2) :=
    (O.P_C1 t ht t' ht').continuous
  have hPb : ∀ z z', |O.P t t' z z'| ≤ C' / d := fun z z' => O.P_sup t ht t' ht' z z'
  have hsum : P_R O.U t t' + (Cop + Cop† + Cop† * Cop) = 0 := by
    have hU : O.U t' t = 1 + Cop := by rw [hCop]; abel
    have hadd : (1 + Cop)† = 1 + Cop† := by
      rw [← ContinuousLinearMap.star_eq_adjoint, star_add, star_one,
        ContinuousLinearMap.star_eq_adjoint]
    unfold P_R
    rw [hU, hadd]
    simp only [← ContinuousLinearMap.mul_def]
    noncomm_ring
  have hneg : P_R O.U t t' - 0 = -(Cop + Cop† + Cop† * Cop) := by
    rw [sub_zero]; exact eq_neg_of_add_eq_zero_left hsum
  have h0r : RepresentsIntegralOperator (fun _ _ => (0 : ℝ)) (0 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) := by
    intro g
    filter_upwards [Lp.coeFn_zero ℝ 2 μ] with x hx
    simp
  have h0c : Continuous (fun _ : Phase × Phase => (0 : ℝ)) := continuous_const
  -- `0 - (Y + Yᵀ + M)` represents `P_R`
  have h3r := pr_represent_sub (K1 := fun _ _ => (0 : ℝ))
    (K2 := fun z z' => Y z z' + transposedKernel Y z z' + M z z') h0r h2r
    (sdx_int_ok (K := fun _ _ => (0 : ℝ)) h0c (B := 0) (fun _ _ => by simp))
    (sdx_int_ok (K := fun z z' => Y z z' + transposedKernel Y z z' + M z z') h2c h2b)
  rw [zero_sub, ← hneg, sub_zero] at h3r
  have hfin := bq_unique (μ := μ) (K₁ := O.P t t')
    (K₂ := fun z z' => 0 - (Y z z' + transposedKernel Y z z' + M z z')) hPc
    (continuous_const.sub h2c) ⟨_, hPb⟩
    ⟨B + B + B * B, fun z z' => by rw [zero_sub, abs_neg]; exact h2b z z'⟩
    (O.P_rep t ht t' ht') h3r
  -- Lipschitz estimates
  have hlipY : ∀ p q : Phase × Phase, |Y p.1 p.2 - Y q.1 q.2| ≤ D * ‖p - q‖ := fun p q => by
    have h := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (f := fun p : Phase × Phase => Y p.1 p.2) (s := univ) (C := D)
      (fun x _ => hYC1.differentiable one_ne_zero x) (fun x _ => hD x) convex_univ
      (mem_univ q) (mem_univ p)
    simpa [Real.norm_eq_abs] using h
  have hfst : ∀ (w a b : Phase), |Y w a - Y w b| ≤ D * ‖a - b‖ := fun w a b => by
    have h := hlipY (w, a) (w, b)
    simpa [Prod.norm_def] using h
  have hMint : ∀ z z' : Phase, Integrable (fun w => Y w z * Y w z') μ := fun z z' =>
    sdx_bdd_int ((hYc.comp (continuous_id.prodMk continuous_const)).mul
      (hYc.comp (continuous_id.prodMk continuous_const))).measurable (D := B * B) (fun w => by
        rw [abs_mul]; exact mul_le_mul (hB _ _) (hB _ _) (abs_nonneg _) hB0)
  have hlipM : ∀ p q : Phase × Phase, |M p.1 p.2 - M q.1 q.2| ≤ 2 * (B * D) * ‖p - q‖ := by
    intro p q
    have h1 : ‖p.1 - q.1‖ ≤ ‖p - q‖ := norm_fst_le (p - q)
    have h2 : ‖p.2 - q.2‖ ≤ ‖p - q‖ := norm_snd_le (p - q)
    have e : M p.1 p.2 - M q.1 q.2 = ∫ w, (Y w p.1 * Y w p.2 - Y w q.1 * Y w q.2) ∂μ := by
      rw [integral_sub (hMint _ _) (hMint _ _)]
      rfl
    rw [e]
    refine sdg_int_const_bound (fun w => ?_)
    have h3 : Y w p.1 * Y w p.2 - Y w q.1 * Y w q.2
        = (Y w p.1 - Y w q.1) * Y w p.2 + Y w q.1 * (Y w p.2 - Y w q.2) := by ring
    rw [h3]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have a1 := mul_le_mul ((hfst w p.1 q.1).trans (mul_le_mul_of_nonneg_left h1 hD0)) (hB w p.2)
      (abs_nonneg _) (mul_nonneg hD0 (norm_nonneg _))
    have a2 := mul_le_mul (hB w q.1) ((hfst w p.2 q.2).trans (mul_le_mul_of_nonneg_left h2 hD0))
      (abs_nonneg _) hB0
    nlinarith
  set L : ℝ := D + D + 2 * (B * D) with hLdef
  have hL0 : 0 ≤ L := by positivity
  have hlip : LipschitzWith L.toNNReal (fun p : Phase × Phase => O.P t t' p.1 p.2) := by
    refine LipschitzWith.of_dist_le_mul fun p q => ?_
    rw [Real.coe_toNNReal L hL0, dist_eq_norm, dist_eq_norm, Real.norm_eq_abs, hfin, hfin]
    have a1 := hlipY p q
    have a2 : |Y p.2 p.1 - Y q.2 q.1| ≤ D * ‖p - q‖ := by
      have h := hlipY p.swap q.swap
      have hs : ‖p.swap - q.swap‖ = ‖p - q‖ := by
        simp only [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Prod.fst_swap, Prod.snd_swap,
          max_comm]
      rwa [hs] at h
    have a3 := hlipM p q
    simp only [transposedKernel]
    rw [abs_le] at a1 a2 a3 ⊢
    rw [hLdef]
    constructor <;> nlinarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2]
  exact ⟨L.toNNReal, fun p => norm_fderiv_le_of_lipschitz ℝ hlip⟩

end RieszChaos.ProofsB
