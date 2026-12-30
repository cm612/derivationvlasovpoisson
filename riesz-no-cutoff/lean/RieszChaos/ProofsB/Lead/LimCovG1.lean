module

public import RieszChaos.ProofsB.Lead.LimCovG
public import RieszChaos.ProofsB.Lead.LimNorm
public import RieszChaos.ProofsB.E4Inc.E4IncPhysFinalCore

@[expose] public section
open MeasureTheory Filter Topology Set
open scoped InnerProduct ENNReal NNReal

namespace RieszChaos.LimCovG1

open RieszChaos RieszChaos.ProofsB RieszChaos.LimNorm RieszChaos.LimJ

/-- The iterated integral of the squared kernel is the HS norm squared of the operator. -/
theorem lim_kernel_sq_eq_hsNorm {μ : Measure Phase} [IsProbabilityMeasure μ]
    {K : Phase → Phase → ℝ} {T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ}
    (hmem : MemLp (Function.uncurry K) 2 (μ.prod μ)) (hT : RepresentsIntegralOperator K T)
    (h : IsHilbertSchmidt T) :
    hsNorm T h ^ 2 = ∫ x, ∫ y, (K x y) ^ 2 ∂μ ∂μ := by
  rw [krn_hsNorm_sq_eq hmem hT h]
  have hint : Integrable (fun p : Phase × Phase => (K p.1 p.2) ^ 2) (μ.prod μ) := by
    simpa [Function.uncurry] using hmem.integrable_sq
  exact integral_prod _ hint

/-- Triangle inequality for squared HS norms: `‖X‖_HS² ≤ 2‖X+J‖_HS² + 2‖J‖_HS²`. -/
theorem lim_hsNorm_sq_le_add {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {X J : E →L[ℝ] E} (hXJ : IsHilbertSchmidt (X + J))
    (hJ : IsHilbertSchmidt J) (hX : IsHilbertSchmidt X) :
    hsNorm X hX ^ 2 ≤ 2 * hsNorm (X + J) hXJ ^ 2 + 2 * hsNorm J hJ ^ 2 := by
  have hnJ : IsHilbertSchmidt (-J) := RieszChaos.Proofs.hl_isHilbertSchmidt_neg hJ
  have hXeq : (X + J) + (-J) = X := by abel
  have hXJnJ : IsHilbertSchmidt ((X + J) + (-J)) := by rw [hXeq]; exact hX
  have htri := ProofsB.hsNorm_add_le hXJ hnJ hXJnJ
  rw [ProofsB.hsNorm_congr_op hXeq hXJnJ hX] at htri
  have hnorm : hsNorm (-J) hnJ = hsNorm J hJ := RieszChaos.ProofsB.hsNorm_neg_eq hJ
  rw [hnorm] at htri
  have h0 : 0 ≤ hsNorm X hX := hsNorm_nonneg X hX
  have h1 : 0 ≤ hsNorm J hJ := hsNorm_nonneg J hJ
  nlinarith [sq_nonneg (hsNorm (X + J) hXJ - hsNorm J hJ)]

/-- `q(t) = t(1+|log t|)` is bounded on `[0,T]` by `T + T² + 1`. -/
lemma lim_qfun_le {T t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) :
    qfun t ≤ T + T ^ 2 + 1 := by
  rcases eq_or_lt_of_le ht0 with h0 | hpos
  · subst h0
    unfold qfun
    simp
    nlinarith [sq_nonneg T]
  · have hl : |Real.log t| ≤ t + t⁻¹ := by
      rw [abs_le]
      constructor
      · have := Real.log_le_sub_one_of_pos (inv_pos.2 hpos)
        rw [Real.log_inv] at this
        have : 0 ≤ t⁻¹ := (inv_pos.2 hpos).le
        linarith
      · have := Real.log_le_sub_one_of_pos hpos
        have : 0 ≤ t⁻¹ := (inv_pos.2 hpos).le
        linarith
    unfold qfun
    have h1 : t * (1 + |Real.log t|) ≤ t * (1 + (t + t⁻¹)) :=
      mul_le_mul_of_nonneg_left (by linarith) ht0
    have h2 : t * (1 + (t + t⁻¹)) = t + t ^ 2 + 1 := by
      field_simp
      ring
    have h3 : t ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ ht0 htT 2
    linarith

/-- **HS bound (3).** For `N ≥ 2` and `t ∈ [0, T]` (with `T = limT T0 B`), the iterated
kernel integral of `P_{N,t}²` is at most `C (ℓ_N + 1)`. -/
theorem lim_P_sq {σ T0 : ℝ} {χ : ℝ → ℝ} {B : SoftBounds} {f : ℝ → Phase → ℝ}
    {fd : ℕ → ℝ → Phase → ℝ} (h : SoftSetup σ T0 χ B f fd) (D : ExactCoulombSetup σ T0 χ f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 2 ≤ N → ∀ t ∈ Icc (0 : ℝ) (limT T0 B),
      ∫ x, ∫ y, (D.ops.Pkernel N 0 t x y) ^ 2 ∂(vlasovMeasure f 0) ∂(vlasovMeasure f 0)
        ≤ C * (softLogScale σ N + 1) := by
  haveI : IsProbabilityMeasure (vlasovMeasure f 0) := E4Inc.e4_prob0 D
  obtain ⟨CN, hCN0, hN⟩ := lim_norm_bound h D
  have hT : 0 < limT T0 B := limT_pos B D.base.hT0
  have hTT0 : limT T0 B ≤ T0 := limT_le_T0 T0 B
  have hcont : ContinuousOn (softBeta f) (Icc 0 (limT T0 B)) :=
    (continuousOn_softBeta h.limitingLegacy).mono (Icc_subset_Icc le_rfl hTT0)
  obtain ⟨Kβ, hKβ⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  have hKβ0 : 0 ≤ Kβ := le_trans (norm_nonneg _) (hKβ 0 ⟨le_rfl, hT.le⟩)
  set T := limT T0 B with hTdef
  have hKq0 : 0 ≤ T + T ^ 2 + 1 := by positivity
  set C3 := 2 * CN ^ 2 * T ^ 4 + 2 * CN * (T + T ^ 2 + 1) + 8 * Kβ with hC3
  have hC30 : 0 ≤ C3 := by
    rw [hC3]
    have a1 : 0 ≤ 2 * CN ^ 2 * T ^ 4 := by positivity
    have a2 : 0 ≤ 2 * CN * (T + T ^ 2 + 1) := mul_nonneg (mul_nonneg (by norm_num) hCN0) hKq0
    have a3 : 0 ≤ 8 * Kβ := mul_nonneg (by norm_num) hKβ0
    linarith
  refine ⟨C3, hC30, fun N hN2 t ht => ?_⟩
  obtain ⟨ht0, htT⟩ := ht
  have htT0 : t ∈ softTimeInterval T0 := ⟨ht0, le_trans htT hTT0⟩
  have hN1 : 1 ≤ N := le_trans (by norm_num) hN2
  obtain ⟨hA, hrep, hmemP, hAHS⟩ := krn_A D hN1 htT0
  obtain ⟨hB1, hB2, -⟩ := hN N hN2
  obtain ⟨hE, hEb⟩ := hB1 t ht0 htT
  obtain ⟨hJ, hJb⟩ := hB2 t ht0 htT
  have hX : IsHilbertSchmidt (famA (fun s => D.ops.Ud N s 0) t) := by
    rw [hA]
    exact hAHS
  have htri := lim_hsNorm_sq_le_add hE hJ hX
  have hXA : hsNorm (famA (fun s => D.ops.Ud N s 0) t) hX
      = hsNorm (A_t_R (D.ops.Ud N) t) hAHS := ProofsB.hsNorm_congr_op hA hX hAHS
  -- the squared HS norm of the operator is the iterated kernel integral of P²
  have hmemN : MemLp (Function.uncurry (fun z z' => -D.ops.Pkernel N 0 t z z')) 2
      ((vlasovMeasure f 0).prod (vlasovMeasure f 0)) := by
    convert hmemP.neg using 1
    funext p
    simp [Function.uncurry]
  have hsqA := lim_kernel_sq_eq_hsNorm hmemN hrep hAHS
  have hiter : ∫ x, ∫ y, (-D.ops.Pkernel N 0 t x y) ^ 2 ∂(vlasovMeasure f 0) ∂(vlasovMeasure f 0)
      = ∫ x, ∫ y, (D.ops.Pkernel N 0 t x y) ^ 2 ∂(vlasovMeasure f 0) ∂(vlasovMeasure f 0) := by
    simp only [neg_sq]
  have hsqA' : hsNorm (A_t_R (D.ops.Ud N) t) hAHS ^ 2
      = ∫ x, ∫ y, (D.ops.Pkernel N 0 t x y) ^ 2 ∂(vlasovMeasure f 0) ∂(vlasovMeasure f 0) := by
    rw [hsqA]
    simp only [neg_sq]
  rw [← hsqA']
  -- bound the pieces
  have hsq1 : hsNorm (famA (fun s => D.ops.Ud N s 0) t + famJ (D.ops.Td N) t) hE ^ 2
      ≤ (CN * t ^ 2) ^ 2 :=
    pow_le_pow_left₀ (hsNorm_nonneg _ _) hEb 2
  have hβ : softBeta f t ≤ Kβ := le_trans (le_abs_self _) (by
    have := hKβ t ⟨ht0, htT⟩
    simpa [Real.norm_eq_abs] using this)
  have hq : qfun t ≤ T + T ^ 2 + 1 := lim_qfun_le ht0 htT
  have hℓ0 : 0 ≤ softLogScale σ N := E4Inc.log_one_div_softCutoffScale_nonneg h.hσ0 hN1
  have hA4 : (CN * t ^ 2) ^ 2 ≤ CN ^ 2 * T ^ 4 := by
    calc (CN * t ^ 2) ^ 2 = CN ^ 2 * t ^ 4 := by ring
      _ ≤ CN ^ 2 * T ^ 4 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht0 htT 4) (sq_nonneg _)
  have hβ' : 4 * softLogScale σ N * softBeta f t ≤ 4 * softLogScale σ N * Kβ :=
    mul_le_mul_of_nonneg_left hβ (mul_nonneg (by norm_num) hℓ0)
  have hq' : CN * qfun t ≤ CN * (T + T ^ 2 + 1) := mul_le_mul_of_nonneg_left hq hCN0
  have hX2 : hsNorm (famA (fun s => D.ops.Ud N s 0) t) hX ^ 2
      ≤ 2 * (CN ^ 2 * T ^ 4) + 2 * (4 * softLogScale σ N * Kβ + CN * (T + T ^ 2 + 1)) := by
    linarith [htri, hsq1, hJb, hA4, hβ', hq']
  have hXA2 : hsNorm (A_t_R (D.ops.Ud N) t) hAHS ^ 2
      = hsNorm (famA (fun s => D.ops.Ud N s 0) t) hX ^ 2 := by
    rw [hXA]
  rw [hXA2]
  have e1 : 0 ≤ (2 * CN ^ 2 * T ^ 4 + 2 * CN * (T + T ^ 2 + 1)) * softLogScale σ N :=
    mul_nonneg (by linarith [mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (sq_nonneg CN)) (pow_nonneg hT.le 4), mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hCN0) hKq0]) hℓ0
  have e2 : 0 ≤ Kβ * softLogScale σ N := mul_nonneg hKβ0 hℓ0
  rw [hC3]
  nlinarith [hX2, e1, e2, hKβ0, hC30]

end RieszChaos.LimCovG1
