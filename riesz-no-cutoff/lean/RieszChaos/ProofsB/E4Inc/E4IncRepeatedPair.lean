module

public import RieszChaos.ProofsB.E4Inc.E4IncProjectionEmpirical
public import RieszChaos.ProofsB.E4Inc.E4IncPhysicalTriple

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology Finset
open scoped ENNReal InnerProductSpace

namespace RieszChaos.ProofsB.E4Inc

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB

variable {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}

/-- `(a+b+c)² ≤ 4(a²+b²+c²)`. -/
private lemma sq_three_add_le (a b c : ℝ) :
    (a + b + c) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2 + c ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (b - c),
    sq_nonneg (a + b + c)]

/-- **Repeated-pair projection decomposition with the overall mean removed.**
After subtracting `((N-1)/N)` times the overall mean of `h = ⟨g, L⟩`, the
repeated-pair sum is controlled by the centred residual and the two empirical
one-particle projections, with squared `L²` norm bounded by
`4 (N⁻² · 80 ML² Rg + N⁻¹ · 4 Arow Rg + N⁻¹ · 4 Acol Rg)`. -/
theorem forceRepeatedPairSum_sub_mean_sq_le {N : ℕ} (hN : 2 ≤ N)
    {μ : Measure Phase} [IsProbabilityMeasure μ]
    (g L : Phase → Phase → Pos)
    (hgm : Measurable (Function.uncurry g)) (hLm : Measurable (Function.uncurry L))
    {Mg ML Arow Acol Rg : ℝ} (hMg0 : 0 ≤ Mg) (hML0 : 0 ≤ ML)
    (hArow0 : 0 ≤ Arow) (hAcol0 : 0 ≤ Acol) (hRg0 : 0 ≤ Rg)
    (hg_bd : ∀ x y : Phase, ‖g x y‖ ≤ Mg)
    (hL_bd : ∀ x y : Phase, ‖L x y‖ ≤ ML)
    (hg_int : Integrable (fun p : Phase × Phase => ‖g p.1 p.2‖ ^ 2) (μ.prod μ))
    (hg_le : ∫ p : Phase × Phase, ‖g p.1 p.2‖ ^ 2 ∂(μ.prod μ) ≤ Rg)
    (hL_row : ∀ x : Phase, ∫ y : Phase, ‖L x y‖ ^ 2 ∂μ ≤ Arow)
    (hL_col : ∀ y : Phase, ∫ x : Phase, ‖L x y‖ ^ 2 ∂μ ≤ Acol) :
    ∫ W : Fin N → Phase,
        (forceRepeatedPairSum g L N W -
          (((N : ℝ) - 1) / (N : ℝ)) *
            pairOverallMean μ (fun x y : Phase => inner ℝ (g x y) (L x y))) ^ 2
        ∂(Measure.pi fun _ : Fin N => μ) ≤
      4 * ((N : ℝ)⁻¹ ^ 2 * (80 * ML ^ 2 * Rg) +
        (N : ℝ)⁻¹ * (4 * Arow * Rg) +
        (N : ℝ)⁻¹ * (4 * Acol * Rg)) := by
  classical
  let h : Phase → Phase → ℝ := fun x y => inner ℝ (g x y) (L x y)
  have hhm : Measurable (Function.uncurry h) := by
    have hh : Measurable (fun p : Phase × Phase => inner ℝ (g p.1 p.2) (L p.1 p.2)) :=
      continuous_inner.measurable.comp (hgm.prodMk hLm)
    change Measurable (fun p : Phase × Phase => inner ℝ (g p.1 p.2) (L p.1 p.2))
    exact hh
  have hhb : ∀ x y : Phase, |h x y| ≤ Mg * ML := by
    intro x y
    have h1 := abs_real_inner_le_norm (g x y) (L x y)
    have h2 := mul_le_mul (hg_bd x y) (hL_bd x y) (norm_nonneg _) hMg0
    exact h1.trans h2
  let νN : Measure (Fin N → Phase) := Measure.pi fun _ : Fin N => μ
  haveI hνprob : IsProbabilityMeasure νN := inferInstance
  let M : ℝ := pairOverallMean μ h
  let ER : (Fin N → Phase) → ℝ := fun W =>
    (N : ℝ)⁻¹ * ∑ i : Fin N, pairRowMean μ h (W i)
  let EC : (Fin N → Phase) → ℝ := fun W =>
    (N : ℝ)⁻¹ * ∑ i : Fin N, pairColMean μ h (W i)
  let res : (Fin N → Phase) → ℝ := fun W =>
    forceRepeatedPairSum g L N W -
      (((N : ℝ) - 1) / (N : ℝ)) * (ER W + EC W + M)
  have hdecomp : ∀ W : Fin N → Phase,
      forceRepeatedPairSum g L N W - (((N : ℝ) - 1) / (N : ℝ)) * M =
        res W + (((N : ℝ) - 1) / (N : ℝ)) * ER W +
          (((N : ℝ) - 1) / (N : ℝ)) * EC W := by
    intro W
    dsimp [res]
    ring
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hcoef0 : 0 ≤ ((N : ℝ) - 1) / (N : ℝ) := by
    have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
    exact div_nonneg (by linarith) hNpos.le
  have hcoef1 : ((N : ℝ) - 1) / (N : ℝ) ≤ 1 := by
    rw [div_le_one hNpos]
    linarith
  have hcoef_sq_le : (((N : ℝ) - 1) / (N : ℝ)) ^ 2 ≤ 1 := by
    have := pow_le_pow_left₀ hcoef0 hcoef1 2
    simpa using this
  -- the four integral bounds
  have hres_bound : ∫ W : Fin N → Phase, (res W) ^ 2 ∂νN ≤
      (N : ℝ)⁻¹ ^ 2 * (80 * ML ^ 2 * Rg) := by
    have h := forceRepeatedPairSum_residual_sq_le (N := N) (μ := μ) hN g L
      hgm hLm hMg0 hML0 hg_bd hL_bd hg_int hg_le
    simpa [res, ER, EC, M, νN, mul_add, add_assoc] using h
  have hER_bound : ∫ W : Fin N → Phase, (ER W) ^ 2 ∂νN ≤
      (N : ℝ)⁻¹ * (4 * Arow * Rg) :=
    empirical_pairRowMean_dot_sq_le (N := N) (by omega : 1 ≤ N) (μ := μ) g L
      hgm hLm hMg0 hML0 hArow0 hRg0 hg_bd hL_bd hg_int hg_le hL_row
  have hEC_bound : ∫ W : Fin N → Phase, (EC W) ^ 2 ∂νN ≤
      (N : ℝ)⁻¹ * (4 * Acol * Rg) :=
    empirical_pairColMean_dot_sq_le (N := N) (by omega : 1 ≤ N) (μ := μ) g L
      hgm hLm hMg0 hML0 hAcol0 hRg0 hg_bd hL_bd hg_int hg_le hL_col
  -- measurability of the three pieces and of the residual
  have hinner_meas : ∀ i j : Fin N, Measurable (fun W : Fin N → Phase =>
      h (W i) (W j)) := by
    intro i j
    have hpair : Measurable (fun W : Fin N → Phase => (W i, W j)) :=
      (measurable_pi_apply i).prodMk (measurable_pi_apply j)
    exact hhm.comp hpair
  have hRmeas : Measurable (fun W : Fin N → Phase => forceRepeatedPairSum g L N W) := by
    unfold forceRepeatedPairSum
    refine measurable_const.mul ?_
    refine Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => ?_
    by_cases hij : i ≠ j
    · simpa [hij] using hinner_meas i j
    · simp [hij, measurable_const]
  have hrowMean_meas : Measurable (pairRowMean μ h) :=
    (hhm.stronglyMeasurable.integral_prod_right'.measurable).sub measurable_const
  have hcolMean_meas : Measurable (pairColMean μ h) :=
    ((hhm.comp measurable_swap).stronglyMeasurable.integral_prod_right'.measurable).sub
      measurable_const
  have hERmeas : Measurable ER := by
    dsimp [ER]
    exact measurable_const.mul
      (Finset.measurable_sum _ fun i _ => hrowMean_meas.comp (measurable_pi_apply i))
  have hECmeas : Measurable EC := by
    dsimp [EC]
    exact measurable_const.mul
      (Finset.measurable_sum _ fun i _ => hcolMean_meas.comp (measurable_pi_apply i))
  have hresmeas : Measurable res := by
    dsimp [res]
    exact hRmeas.sub (measurable_const.mul ((hERmeas.add hECmeas).add measurable_const))
  -- boundedness (crude, enough for integrability)
  let B : ℝ := Mg * ML
  have hB0 : 0 ≤ B := mul_nonneg hMg0 hML0
  have hsum_bound : ∀ (F : Fin N → Fin N → ℝ), (∀ i j, |F i j| ≤ B) →
      |∑ i : Fin N, ∑ j : Fin N, F i j| ≤ (N : ℝ) * (N : ℝ) * B := by
    intro F hF
    calc |∑ i : Fin N, ∑ j : Fin N, F i j|
        ≤ ∑ i : Fin N, |∑ j : Fin N, F i j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin N, ∑ j : Fin N, |F i j| :=
          Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin N, ∑ j : Fin N, B :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hF i j
      _ = (N : ℝ) * (N : ℝ) * B := by
          simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  have hRbound : ∀ W : Fin N → Phase,
      |forceRepeatedPairSum g L N W| ≤ B := by
    intro W
    unfold forceRepeatedPairSum
    have hterm : ∀ i j : Fin N,
        |if i ≠ j then h (W i) (W j) else 0| ≤ B := by
      intro i j
      by_cases hij : i ≠ j
      · simpa [hij] using hhb (W i) (W j)
      · simp [hij, hB0]
    have hs := hsum_bound (fun i j => if i ≠ j then h (W i) (W j) else 0) hterm
    calc |((N : ℝ)⁻¹) ^ 2 * ∑ i : Fin N, ∑ j : Fin N,
          (if i ≠ j then h (W i) (W j) else 0)|
        = ((N : ℝ)⁻¹) ^ 2 * |∑ i : Fin N, ∑ j : Fin N,
            (if i ≠ j then h (W i) (W j) else 0)| := by
          rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
      _ ≤ ((N : ℝ)⁻¹) ^ 2 * ((N : ℝ) * (N : ℝ) * B) :=
          mul_le_mul_of_nonneg_left hs (sq_nonneg _)
      _ = B := by
          have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNpos
          field_simp [hNne]
  have hrow_bd : ∀ x : Phase, |pairRowMean μ h x| ≤ 2 * B :=
    fun x => pairRowMean_abs_le hhm hB0 hhb x
  have hcol_bd : ∀ y : Phase, |pairColMean μ h y| ≤ 2 * B :=
    fun y => pairColMean_abs_le hhm hB0 hhb y
  have hERbound : ∀ W : Fin N → Phase, |ER W| ≤ 2 * B := by
    intro W
    have hsum : |∑ i : Fin N, pairRowMean μ h (W i)| ≤ (N : ℝ) * (2 * B) := by
      calc |∑ i : Fin N, pairRowMean μ h (W i)|
          ≤ ∑ i : Fin N, |pairRowMean μ h (W i)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin N, (2 * B) :=
            Finset.sum_le_sum fun i _ => hrow_bd (W i)
        _ = (N : ℝ) * (2 * B) := by
            simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    dsimp [ER]
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hNpos.le)]
    calc (N : ℝ)⁻¹ * |∑ i : Fin N, pairRowMean μ h (W i)|
        ≤ (N : ℝ)⁻¹ * ((N : ℝ) * (2 * B)) :=
          mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hNpos.le)
      _ = 2 * B := by
          have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNpos
          field_simp [hNne]
  have hECbound : ∀ W : Fin N → Phase, |EC W| ≤ 2 * B := by
    intro W
    have hsum : |∑ i : Fin N, pairColMean μ h (W i)| ≤ (N : ℝ) * (2 * B) := by
      calc |∑ i : Fin N, pairColMean μ h (W i)|
          ≤ ∑ i : Fin N, |pairColMean μ h (W i)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin N, (2 * B) :=
            Finset.sum_le_sum fun i _ => hcol_bd (W i)
        _ = (N : ℝ) * (2 * B) := by
            simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    dsimp [EC]
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hNpos.le)]
    calc (N : ℝ)⁻¹ * |∑ i : Fin N, pairColMean μ h (W i)|
        ≤ (N : ℝ)⁻¹ * ((N : ℝ) * (2 * B)) :=
          mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hNpos.le)
      _ = 2 * B := by
          have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNpos
          field_simp [hNne]
  have hMbound : |M| ≤ B := by
    have hh_int : Integrable (Function.uncurry h) (μ.prod μ) :=
      integrable_bdd_prob hhm (fun p => hhb p.1 p.2)
    dsimp [M, pairOverallMean]
    calc |∫ p : Phase × Phase, h p.1 p.2 ∂(μ.prod μ)|
        ≤ ∫ p : Phase × Phase, |h p.1 p.2| ∂(μ.prod μ) := abs_integral_le_integral_abs
      _ ≤ ∫ _p : Phase × Phase, B ∂(μ.prod μ) :=
          integral_mono hh_int.abs (integrable_const _) (fun p => hhb p.1 p.2)
      _ = B := by rw [integral_const, probReal_univ]; simp
  have hresbound : ∀ W : Fin N → Phase, |res W| ≤ 6 * B := by
    intro W
    have hERb := hERbound W
    have hECb := hECbound W
    have hMb := hMbound
    have hinner : |(ER W + EC W + M)| ≤ 5 * B := by
      calc |ER W + EC W + M| ≤ |ER W + EC W| + |M| := abs_add_le _ _
        _ ≤ |ER W| + |EC W| + |M| := by
            have := abs_add_le (ER W) (EC W); linarith
        _ ≤ 2 * B + 2 * B + B := by linarith
        _ = 5 * B := by ring
    have hcoef_abs : |((N : ℝ) - 1) / (N : ℝ)| ≤ 1 := by
      rw [abs_of_nonneg hcoef0]; exact hcoef1
    have hmul : |(((N : ℝ) - 1) / (N : ℝ)) * (ER W + EC W + M)| ≤ 5 * B := by
      rw [abs_mul]
      have := mul_le_mul hcoef_abs hinner (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
      simpa using this
    dsimp [res]
    calc |forceRepeatedPairSum g L N W -
          (((N : ℝ) - 1) / (N : ℝ)) * (ER W + EC W + M)|
        ≤ |forceRepeatedPairSum g L N W| +
            |(((N : ℝ) - 1) / (N : ℝ)) * (ER W + EC W + M)| := abs_sub _ _
      _ ≤ B + 5 * B := add_le_add (hRbound W) hmul
      _ = 6 * B := by ring
  have hres_sq_int : Integrable (fun W : Fin N → Phase => (res W) ^ 2) νN := by
    refine integrable_bdd_prob (hresmeas.pow_const 2) (C := (6 * B) ^ 2) fun W => ?_
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hresbound W) 2
  have hER_sq_int : Integrable (fun W : Fin N → Phase => (ER W) ^ 2) νN := by
    refine integrable_bdd_prob (hERmeas.pow_const 2) (C := (2 * B) ^ 2) fun W => ?_
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hERbound W) 2
  have hEC_sq_int : Integrable (fun W : Fin N → Phase => (EC W) ^ 2) νN := by
    refine integrable_bdd_prob (hECmeas.pow_const 2) (C := (2 * B) ^ 2) fun W => ?_
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hECbound W) 2
  -- pointwise bound and integration
  have hpt : ∀ W : Fin N → Phase,
      (forceRepeatedPairSum g L N W - (((N : ℝ) - 1) / (N : ℝ)) * M) ^ 2 ≤
        4 * ((res W) ^ 2 + (ER W) ^ 2 + (EC W) ^ 2) := by
    intro W
    rw [hdecomp W]
    have h1 := sq_three_add_le (res W) ((((N : ℝ) - 1) / (N : ℝ)) * ER W)
      ((((N : ℝ) - 1) / (N : ℝ)) * EC W)
    have hERsq : ((((N : ℝ) - 1) / (N : ℝ)) * ER W) ^ 2 ≤ (ER W) ^ 2 := by
      rw [mul_pow]; exact mul_le_of_le_one_left (sq_nonneg _) hcoef_sq_le
    have hECsq : ((((N : ℝ) - 1) / (N : ℝ)) * EC W) ^ 2 ≤ (EC W) ^ 2 := by
      rw [mul_pow]; exact mul_le_of_le_one_left (sq_nonneg _) hcoef_sq_le
    nlinarith
  have hLHS_int : Integrable (fun W : Fin N → Phase =>
      (forceRepeatedPairSum g L N W - (((N : ℝ) - 1) / (N : ℝ)) * M) ^ 2) νN := by
    have hm : Measurable (fun W : Fin N → Phase =>
        forceRepeatedPairSum g L N W - (((N : ℝ) - 1) / (N : ℝ)) * M) :=
      hRmeas.sub measurable_const
    have hb : ∀ W : Fin N → Phase,
        |forceRepeatedPairSum g L N W - (((N : ℝ) - 1) / (N : ℝ)) * M| ≤
          2 * (6 * B) := by
      intro W
      have hMb := hMbound
      have hcoef_abs : |((N : ℝ) - 1) / (N : ℝ)| ≤ 1 := by
        rw [abs_of_nonneg hcoef0]; exact hcoef1
      have hmul : |(((N : ℝ) - 1) / (N : ℝ)) * M| ≤ B := by
        rw [abs_mul]
        have := mul_le_mul hcoef_abs hMb (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
        simpa using this
      calc |forceRepeatedPairSum g L N W - (((N : ℝ) - 1) / (N : ℝ)) * M|
          ≤ |forceRepeatedPairSum g L N W| + |(((N : ℝ) - 1) / (N : ℝ)) * M| := abs_sub _ _
        _ ≤ B + B := add_le_add (hRbound W) hmul
        _ ≤ 2 * (6 * B) := by nlinarith [hB0]
    refine integrable_bdd_prob (hm.pow_const 2) (C := (2 * (6 * B)) ^ 2) fun W => ?_
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hb W) 2
  have hRHS_int : Integrable (fun W : Fin N → Phase =>
      4 * ((res W) ^ 2 + (ER W) ^ 2 + (EC W) ^ 2)) νN :=
    (((hres_sq_int.add hER_sq_int).add hEC_sq_int).const_mul 4)
  have hmono := integral_mono hLHS_int hRHS_int hpt
  have hRHS_val : ∫ W : Fin N → Phase,
      4 * ((res W) ^ 2 + (ER W) ^ 2 + (EC W) ^ 2) ∂νN =
      4 * ((∫ W : Fin N → Phase, (res W) ^ 2 ∂νN) +
        (∫ W : Fin N → Phase, (ER W) ^ 2 ∂νN) +
        (∫ W : Fin N → Phase, (EC W) ^ 2 ∂νN)) := by
    rw [integral_const_mul]
    have h1 : Integrable (fun W : Fin N → Phase => res W ^ 2 + ER W ^ 2) νN :=
      hres_sq_int.add hER_sq_int
    rw [integral_add h1 hEC_sq_int, integral_add hres_sq_int hER_sq_int]
  calc ∫ W : Fin N → Phase,
        (forceRepeatedPairSum g L N W -
          (((N : ℝ) - 1) / (N : ℝ)) * M) ^ 2 ∂νN
      ≤ ∫ W : Fin N → Phase,
          4 * ((res W) ^ 2 + (ER W) ^ 2 + (EC W) ^ 2) ∂νN := hmono
    _ = 4 * ((∫ W : Fin N → Phase, (res W) ^ 2 ∂νN) +
        (∫ W : Fin N → Phase, (ER W) ^ 2 ∂νN) +
        (∫ W : Fin N → Phase, (EC W) ^ 2 ∂νN)) := hRHS_val
    _ ≤ 4 * ((N : ℝ)⁻¹ ^ 2 * (80 * ML ^ 2 * Rg) +
        (N : ℝ)⁻¹ * (4 * Arow * Rg) +
        (N : ℝ)⁻¹ * (4 * Acol * Rg)) := by
        gcongr

end RieszChaos.ProofsB.E4Inc
