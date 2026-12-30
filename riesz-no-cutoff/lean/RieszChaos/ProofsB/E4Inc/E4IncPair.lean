module

public import RieszChaos.ProofsB.IndEAbs

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Finset
open scoped ENNReal

namespace RieszChaos.ProofsB.E4Inc

open RieszChaos.ProofsB

variable {X : Type*} [MeasurableSpace X]

/-- **Second moment of a centred empirical mean.**  For a bounded measurable
function `f` with zero mean under a probability measure `μ`, the centred
empirical mean over `N` independent samples has squared `L²` norm at most
`N⁻¹ ∫ f²`. -/
theorem empiricalMean_sq_le {N : ℕ} (hN : 1 ≤ N)
    (μ : Measure X) [IsProbabilityMeasure μ]
    (f : X → ℝ) (hfm : Measurable f) {C : ℝ} (hfb : ∀ x, |f x| ≤ C)
    (hmean : ∫ x, f x ∂μ = 0) :
    ∫ W : Fin N → X, ((N : ℝ)⁻¹ * ∑ i : Fin N, f (W i)) ^ 2
        ∂(Measure.pi fun _ : Fin N => μ) ≤
      (N : ℝ)⁻¹ * ∫ x : X, (f x) ^ 2 ∂μ := by
  classical
  let νN : Measure (Fin N → X) := Measure.pi fun _ : Fin N => μ
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hf2_int : Integrable (fun x : X => f x ^ 2) μ := by
    refine inde_int_bdd μ (fun x => f x ^ 2) (hfm.pow_const 2) (C ^ 2) (fun x => by
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hfb x) 2)
  have hmeas_pair : ∀ i j : Fin N,
      Measurable (fun W : Fin N → X => f (W i) * f (W j)) := by
    intro i j
    exact (hfm.comp (measurable_pi_apply i)).mul (hfm.comp (measurable_pi_apply j))
  have hfb_abs : ∀ x : X, |f x| ≤ |C| := fun x => le_trans (hfb x) (le_abs_self C)
  have hint_pair : ∀ i j : Fin N,
      Integrable (fun W : Fin N → X => f (W i) * f (W j)) νN := by
    intro i j
    refine inde_int_bdd νN _ (hmeas_pair i j) (|C| ^ 2) (fun W => by
      calc |f (W i) * f (W j)| = |f (W i)| * |f (W j)| := abs_mul _ _
        _ ≤ |C| * |C| := mul_le_mul (hfb_abs (W i)) (hfb_abs (W j))
              (abs_nonneg _) (abs_nonneg C)
        _ = |C| ^ 2 := by ring)
  have hdiag : ∀ i : Fin N,
      ∫ W : Fin N → X, f (W i) ^ 2 ∂νN = ∫ x : X, f x ^ 2 ∂μ := by
    intro i
    have hmp := measurePreserving_eval (μ := fun _ : Fin N => μ) i
    rw [← hmp.map_eq]
    rw [integral_map (measurable_pi_apply i).aemeasurable ((hfm.pow_const 2).aestronglyMeasurable)]
  have hoff : ∀ i j : Fin N, i ≠ j →
      ∫ W : Fin N → X, f (W i) * f (W j) ∂νN = 0 := by
    intro i j hij
    have hFm : Measurable (Function.uncurry fun x y : X => f x * f y) :=
      (hfm.comp measurable_fst).mul (hfm.comp measurable_snd)
    have h1 := inda_two_marginal μ ![i, j] (inda_pair_inj hij)
      (fun x y : X => f x * f y) hFm
    have h2 : (∫ p : X × X, f p.1 * f p.2 ∂(μ.prod μ)) =
        (∫ x : X, f x ∂μ) * (∫ y : X, f y ∂μ) := integral_prod_mul f f
    exact h1.trans (h2.trans (by rw [hmean, zero_mul]))
  have hsum_expand : ∫ W : Fin N → X, (∑ i : Fin N, f (W i)) ^ 2 ∂νN =
      ∑ i : Fin N, ∑ j : Fin N,
        ∫ W : Fin N → X, f (W i) * f (W j) ∂νN := by
    calc ∫ W : Fin N → X, (∑ i : Fin N, f (W i)) ^ 2 ∂νN
        = ∫ W : Fin N → X, ∑ i : Fin N, ∑ j : Fin N, f (W i) * f (W j) ∂νN := by
          congr 1
          funext W
          rw [sq, Finset.sum_mul_sum]
      _ = ∑ i : Fin N, ∫ W : Fin N → X, ∑ j : Fin N, f (W i) * f (W j) ∂νN := by
          rw [integral_finsetSum]
          intro i _
          exact integrable_finsetSum _ fun j _ => hint_pair i j
      _ = ∑ i : Fin N, ∑ j : Fin N,
            ∫ W : Fin N → X, f (W i) * f (W j) ∂νN := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [integral_finsetSum]
          intro j _
          exact hint_pair i j
  have hsum_eval : ∑ i : Fin N, ∑ j : Fin N,
        ∫ W : Fin N → X, f (W i) * f (W j) ∂νN =
      (N : ℝ) * ∫ x : X, f x ^ 2 ∂μ := by
    have hinner : ∀ i : Fin N, ∑ j : Fin N,
        ∫ W : Fin N → X, f (W i) * f (W j) ∂νN = ∫ x : X, f x ^ 2 ∂μ := by
      intro i
      rw [Finset.sum_eq_single i]
      · simpa [sq] using hdiag i
      · intro j _ hji
        exact hoff i j (Ne.symm hji)
      · intro hi
        exact (hi (Finset.mem_univ i)).elim
    simp_rw [hinner]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hscale : ∫ W : Fin N → X, ((N : ℝ)⁻¹ * ∑ i : Fin N, f (W i)) ^ 2 ∂νN =
      ((N : ℝ)⁻¹) ^ 2 * ∫ W : Fin N → X, (∑ i : Fin N, f (W i)) ^ 2 ∂νN := by
    have hpow : ∀ W : Fin N → X,
        ((N : ℝ)⁻¹ * ∑ i : Fin N, f (W i)) ^ 2 =
          ((N : ℝ)⁻¹) ^ 2 * (∑ i : Fin N, f (W i)) ^ 2 := fun W => by ring
    simp_rw [hpow]
    exact integral_const_mul _ _
  rw [hscale, hsum_expand, hsum_eval]
  have harith : ((N : ℝ)⁻¹) ^ 2 * ((N : ℝ) * ∫ x : X, f x ^ 2 ∂μ) =
      (N : ℝ)⁻¹ * ∫ x : X, f x ^ 2 ∂μ := by
    field_simp [hNpos.ne']
  exact le_of_eq harith

/-- Overall double mean of a two-variable kernel. -/
noncomputable def pairOverallMean (μ : Measure X) (h : X → X → ℝ) : ℝ :=
  ∫ p : X × X, h p.1 p.2 ∂(μ.prod μ)

/-- Row-mean projection after subtracting the overall double mean. -/
noncomputable def pairRowMean (μ : Measure X) (h : X → X → ℝ) (x : X) : ℝ :=
  (∫ y : X, h x y ∂μ) - pairOverallMean μ h

/-- Column-mean projection after subtracting the overall double mean. -/
noncomputable def pairColMean (μ : Measure X) (h : X → X → ℝ) (y : X) : ℝ :=
  (∫ x : X, h x y ∂μ) - pairOverallMean μ h

/-- Doubly centred part of a two-variable kernel. -/
noncomputable def pairCenteredKernel (μ : Measure X) (h : X → X → ℝ)
    (x y : X) : ℝ :=
  h x y - pairRowMean μ h x - pairColMean μ h y - pairOverallMean μ h

/-- **Ordered-pair residual decomposition.**  After removing the overall mean
and the two empirical one-particle projections, the ordered off-diagonal pair
average of `h` is the centred ordered pair average of the doubly centred
kernel `pairCenteredKernel μ h`, with an explicit factor `N⁻²`. -/
theorem orderedPair_decomp_residual {N : ℕ} (hN : 2 ≤ N)
    (μ : Measure X) [IsProbabilityMeasure μ]
    (h : X → X → ℝ) (hhm : Measurable (Function.uncurry h))
    {C : ℝ} (hhb : ∀ x y, |h x y| ≤ C) :
    ∫ W : Fin N → X,
        ((((N : ℝ)⁻¹) ^ 2 * ∑ i : Fin N, ∑ j : Fin N,
              if i ≠ j then h (W i) (W j) else 0) -
            (((N : ℝ) - 1) / (N : ℝ) *
              ((N : ℝ)⁻¹ * ∑ i : Fin N, pairRowMean μ h (W i) +
                (N : ℝ)⁻¹ * ∑ i : Fin N, pairColMean μ h (W i) +
                pairOverallMean μ h))) ^ 2
        ∂(Measure.pi fun _ : Fin N => μ) ≤
      (N : ℝ)⁻¹ ^ 2 *
        (2 * ∫ p : X × X, (pairCenteredKernel μ h p.1 p.2) ^ 2
          ∂(μ.prod μ)) := by
  classical
  let R : X → ℝ := pairRowMean μ h
  let S : X → ℝ := pairColMean μ h
  let M : ℝ := pairOverallMean μ h
  let m : X → X → ℝ := pairCenteredKernel μ h
  let νN : Measure (Fin N → X) := Measure.pi fun _ : Fin N => μ
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN2R : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hhb_abs : ∀ x y, |h x y| ≤ |C| := fun x y => le_trans (hhb x y) (le_abs_self C)
  have hh_int : Integrable (Function.uncurry h) (μ.prod μ) :=
    inde_int_bdd _ _ hhm |C| (fun p => hhb_abs p.1 p.2)
  have hrow_meas : Measurable (fun x : X => ∫ y : X, h x y ∂μ) :=
    hhm.stronglyMeasurable.integral_prod_right'.measurable
  have hcol_meas : Measurable (fun y : X => ∫ x : X, h x y ∂μ) :=
    ((hhm.comp measurable_swap).stronglyMeasurable.integral_prod_right').measurable
  have hrow_int : Integrable (fun x : X => ∫ y : X, h x y ∂μ) μ :=
    hh_int.integral_prod_left
  have hcol_int : Integrable (fun y : X => ∫ x : X, h x y ∂μ) μ :=
    hh_int.integral_prod_right
  have hrow_bd : ∀ x : X, |∫ y : X, h x y ∂μ| ≤ |C| := by
    intro x
    have hslice : Integrable (fun y : X => h x y) μ :=
      inde_int_bdd μ (fun y => h x y)
        (hhm.comp (measurable_const.prodMk measurable_id)) |C| (fun y => hhb_abs x y)
    calc |∫ y : X, h x y ∂μ| ≤ ∫ y : X, |h x y| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ _y : X, |C| ∂μ := integral_mono hslice.abs (integrable_const _) (fun y => hhb_abs x y)
      _ = |C| := by rw [integral_const, probReal_univ]; simp
  have hcol_bd : ∀ y : X, |∫ x : X, h x y ∂μ| ≤ |C| := by
    intro y
    have hslice : Integrable (fun x : X => h x y) μ :=
      inde_int_bdd μ (fun x => h x y)
        (hhm.comp (measurable_id.prodMk measurable_const)) |C| (fun x => hhb_abs x y)
    calc |∫ x : X, h x y ∂μ| ≤ ∫ x : X, |h x y| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ _x : X, |C| ∂μ := integral_mono hslice.abs (integrable_const _) (fun x => hhb_abs x y)
      _ = |C| := by rw [integral_const, probReal_univ]; simp
  have hM_bd : |M| ≤ |C| := by
    dsimp [M, pairOverallMean]
    have h1 : |∫ p : X × X, h p.1 p.2 ∂(μ.prod μ)| ≤
        ∫ p : X × X, |h p.1 p.2| ∂(μ.prod μ) := abs_integral_le_integral_abs
    have h2 : ∫ p : X × X, |h p.1 p.2| ∂(μ.prod μ) ≤ ∫ _p : X × X, |C| ∂(μ.prod μ) :=
      integral_mono hh_int.abs (integrable_const _) (fun p => hhb_abs p.1 p.2)
    have h3 : ∫ _p : X × X, |C| ∂(μ.prod μ) = |C| := by
      rw [integral_const, probReal_univ]; simp
    exact h1.trans (h2.trans (le_of_eq h3))
  have hR_meas : Measurable R := hrow_meas.sub measurable_const
  have hS_meas : Measurable S := hcol_meas.sub measurable_const
  have hR_int : Integrable R μ := hrow_int.sub (integrable_const M)
  have hS_int : Integrable S μ := hcol_int.sub (integrable_const M)
  have hR_mean : ∫ x : X, R x ∂μ = 0 := by
    have hFub : ∫ x : X, (∫ y : X, h x y ∂μ) ∂μ = M :=
      (integral_prod (Function.uncurry h) hh_int).symm
    dsimp [R, pairRowMean]
    rw [integral_sub hrow_int (integrable_const M), hFub]
    simp [probReal_univ]
  have hS_mean : ∫ y : X, S y ∂μ = 0 := by
    have hFub : ∫ y : X, (∫ x : X, h x y ∂μ) ∂μ = M :=
      (integral_prod_symm (Function.uncurry h) hh_int).symm
    dsimp [S, pairColMean]
    rw [integral_sub hcol_int (integrable_const M), hFub]
    simp [probReal_univ]
  have hR_bd : ∀ x, |R x| ≤ 2 * |C| := by
    intro x
    dsimp [R, pairRowMean]
    calc |(∫ y : X, h x y ∂μ) - M|
        ≤ |∫ y : X, h x y ∂μ| + |M| := abs_sub _ _
      _ ≤ |C| + |C| := add_le_add (hrow_bd x) hM_bd
      _ = 2 * |C| := by ring
  have hS_bd : ∀ y, |S y| ≤ 2 * |C| := by
    intro y
    dsimp [S, pairColMean]
    calc |(∫ x : X, h x y ∂μ) - M|
        ≤ |∫ x : X, h x y ∂μ| + |M| := abs_sub _ _
      _ ≤ |C| + |C| := add_le_add (hcol_bd y) hM_bd
      _ = 2 * |C| := by ring
  have hm_def : ∀ x y, m x y = h x y - R x - S y - M := by
    intro x y; dsimp [m, R, S, M, pairCenteredKernel, pairRowMean, pairColMean]
  have hm_meas : Measurable (Function.uncurry m) := by
    have hRc : Measurable (fun p : X × X => R p.1) := hR_meas.comp measurable_fst
    have hSc : Measurable (fun p : X × X => S p.2) := hS_meas.comp measurable_snd
    dsimp [Function.uncurry, m]
    exact hhm.sub hRc |>.sub hSc |>.sub measurable_const
  have hm_bd : ∀ x y, |m x y| ≤ 6 * |C| := by
    intro x y
    rw [hm_def]
    have e1 := abs_sub (h x y) (R x)
    have e2 := abs_sub (h x y - R x) (S y)
    have e3 := abs_sub (h x y - R x - S y) M
    have hH := hhb_abs x y
    have hR := hR_bd x
    have hS := hS_bd y
    have hM := hM_bd
    linarith [abs_nonneg (h x y), abs_nonneg (R x), abs_nonneg (S y), abs_nonneg M]
  have hm_slice_first : ∀ y : X, Integrable (fun x => m x y) μ := by
    intro y
    exact inde_int_bdd μ (fun x => m x y)
      (hm_meas.comp (measurable_id.prodMk measurable_const)) (6 * |C|)
      (fun x => hm_bd x y)
  have hm_slice_second : ∀ x : X, Integrable (fun y => m x y) μ := by
    intro x
    exact inde_int_bdd μ (fun y => m x y)
      (hm_meas.comp (measurable_const.prodMk measurable_id)) (6 * |C|)
      (fun y => hm_bd x y)
  have hcL : ∀ y : X, ∫ x : X, m x y ∂μ = 0 := by
    intro y
    have hcol_slice : Integrable (fun x : X => h x y) μ :=
      inde_int_bdd μ (fun x => h x y)
        (hhm.comp (measurable_id.prodMk measurable_const)) |C| (fun x => hhb_abs x y)
    have hsub1 : Integrable (fun x : X => h x y - R x) μ :=
      hcol_slice.sub hR_int
    have hsub2 : Integrable (fun x : X => h x y - R x - S y) μ :=
      hsub1.sub (integrable_const (S y))
    calc ∫ x : X, m x y ∂μ
        = ∫ x : X, (h x y - R x - S y - M) ∂μ := by
          apply integral_congr_ae
          filter_upwards with x
          rw [hm_def]
      _ = (∫ x : X, (h x y - R x - S y) ∂μ) - ∫ _x : X, M ∂μ :=
          integral_sub hsub2 (integrable_const M)
      _ = ((∫ x : X, (h x y - R x) ∂μ) - ∫ _x : X, S y ∂μ) - ∫ _x : X, M ∂μ := by
          rw [integral_sub hsub1 (integrable_const (S y))]
      _ = (((∫ x : X, h x y ∂μ) - ∫ x : X, R x ∂μ) - ∫ _x : X, S y ∂μ) -
            ∫ _x : X, M ∂μ := by
          rw [integral_sub hcol_slice hR_int]
      _ = 0 := by
          rw [hR_mean]
          simp [S, pairColMean, M, probReal_univ]
  have hcR : ∀ x : X, ∫ y : X, m x y ∂μ = 0 := by
    intro x
    have hrow_slice : Integrable (fun y : X => h x y) μ :=
      inde_int_bdd μ (fun y => h x y)
        (hhm.comp (measurable_const.prodMk measurable_id)) |C| (fun y => hhb_abs x y)
    have hsub1 : Integrable (fun y : X => h x y - R x) μ :=
      hrow_slice.sub (integrable_const (R x))
    have hsub2 : Integrable (fun y : X => h x y - R x - S y) μ :=
      hsub1.sub hS_int
    calc ∫ y : X, m x y ∂μ
        = ∫ y : X, (h x y - R x - S y - M) ∂μ := by
          apply integral_congr_ae
          filter_upwards with y
          rw [hm_def]
      _ = (∫ y : X, (h x y - R x - S y) ∂μ) - ∫ _y : X, M ∂μ :=
          integral_sub hsub2 (integrable_const M)
      _ = ((∫ y : X, (h x y - R x) ∂μ) - ∫ y : X, S y ∂μ) - ∫ _y : X, M ∂μ := by
          rw [integral_sub hsub1 hS_int]
      _ = (((∫ y : X, h x y ∂μ) - ∫ _y : X, R x ∂μ) - ∫ y : X, S y ∂μ) -
            ∫ _y : X, M ∂μ := by
          rw [integral_sub hrow_slice (integrable_const (R x))]
      _ = 0 := by
          rw [hS_mean]
          simp [R, pairRowMean, M, probReal_univ]
  have hsum_left : ∀ (f : Fin N → ℝ),
      (∑ i : Fin N, ∑ j : Fin N, if i ≠ j then f i else 0) =
        ((N : ℝ) - 1) * ∑ i : Fin N, f i := by
    intro f
    have hinner : ∀ i : Fin N,
        (∑ j : Fin N, if i ≠ j then f i else 0) = ((N : ℝ) - 1) * f i := by
      intro i
      have hfilt : (Finset.univ.filter (fun j : Fin N => i ≠ j)) = Finset.univ.erase i := by
        ext j; simp [eq_comm]
      rw [← Finset.sum_filter, hfilt, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      have h1 : (1 : ℕ) ≤ N := by omega
      rw [Nat.cast_sub h1]
      push_cast
      ring
    simp_rw [hinner, ← Finset.mul_sum]
  have hsum_right : ∀ (f : Fin N → ℝ),
      (∑ i : Fin N, ∑ j : Fin N, if i ≠ j then f j else 0) =
        ((N : ℝ) - 1) * ∑ j : Fin N, f j := by
    intro f
    rw [Finset.sum_comm]
    simpa [ne_comm] using hsum_left f
  have hres_point : ∀ W : Fin N → X,
      ((((N : ℝ)⁻¹) ^ 2 * ∑ i : Fin N, ∑ j : Fin N,
            if i ≠ j then h (W i) (W j) else 0) -
          (((N : ℝ) - 1) / (N : ℝ) *
            ((N : ℝ)⁻¹ * ∑ i : Fin N, R (W i) +
              (N : ℝ)⁻¹ * ∑ i : Fin N, S (W i) + M))) =
        (N : ℝ)⁻¹ * ((N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j : Fin N,
          if i ≠ j then m (W i) (W j) else 0) := by
    intro W
    let Sm : ℝ := ∑ i : Fin N, ∑ j : Fin N,
      if i ≠ j then m (W i) (W j) else 0
    let SR : ℝ := ∑ i : Fin N, ∑ j : Fin N, if i ≠ j then R (W i) else 0
    let SS : ℝ := ∑ i : Fin N, ∑ j : Fin N, if i ≠ j then S (W j) else 0
    let SM : ℝ := ∑ i : Fin N, ∑ j : Fin N, if i ≠ j then M else 0
    have hh_sum : (∑ i : Fin N, ∑ j : Fin N,
        if i ≠ j then h (W i) (W j) else 0) = Sm + SR + SS + SM := by
      calc (∑ i : Fin N, ∑ j : Fin N, if i ≠ j then h (W i) (W j) else 0)
          = ∑ i : Fin N, ∑ j : Fin N,
              ((if i ≠ j then m (W i) (W j) else 0) +
                (if i ≠ j then R (W i) else 0) +
                (if i ≠ j then S (W j) else 0) +
                (if i ≠ j then M else 0)) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            by_cases hij : i ≠ j
            · simp [hij, hm_def]; ring
            · simp [hij]
        _ = Sm + SR + SS + SM := by
            simp only [Finset.sum_add_distrib]
            dsimp [Sm, SR, SS, SM]
    have hSR : SR = ((N : ℝ) - 1) * ∑ i : Fin N, R (W i) := hsum_left (fun i => R (W i))
    have hSS : SS = ((N : ℝ) - 1) * ∑ j : Fin N, S (W j) := hsum_right (fun j => S (W j))
    have hSM : SM = ((N : ℝ) - 1) * ((N : ℝ) * M) := by
      calc SM = ((N : ℝ) - 1) * ∑ _i : Fin N, M := hsum_left (fun _ => M)
        _ = ((N : ℝ) - 1) * ((N : ℝ) * M) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hh_sum, hSR, hSS, hSM]
    dsimp [Sm]
    have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
    field_simp [hNne]
    ring
  have hI_m : Integrable (fun p : X × X => m p.1 p.2 ^ 2) (μ.prod μ) :=
    inde_int_bdd _ _ (hm_meas.pow_const 2) ((6 * |C|) ^ 2) (fun p => by
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hm_bd p.1 p.2) 2)
  have hT := inda_A2 (N := N) μ m hm_meas hI_m hcL hcR
  have hEqW : ∀ W : Fin N → X,
      ((((N : ℝ)⁻¹) ^ 2 * ∑ i : Fin N, ∑ j : Fin N,
            if i ≠ j then h (W i) (W j) else 0) -
          (((N : ℝ) - 1) / (N : ℝ) *
            ((N : ℝ)⁻¹ * ∑ i : Fin N, pairRowMean μ h (W i) +
              (N : ℝ)⁻¹ * ∑ i : Fin N, pairColMean μ h (W i) +
              pairOverallMean μ h))) =
      (N : ℝ)⁻¹ * ((N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j : Fin N,
        if i ≠ j then m (W i) (W j) else 0) := fun W => by
        simpa [R, S, M] using hres_point W
  calc ∫ W : Fin N → X,
        ((((N : ℝ)⁻¹) ^ 2 * ∑ i : Fin N, ∑ j : Fin N,
              if i ≠ j then h (W i) (W j) else 0) -
            (((N : ℝ) - 1) / (N : ℝ) *
              ((N : ℝ)⁻¹ * ∑ i : Fin N, pairRowMean μ h (W i) +
                (N : ℝ)⁻¹ * ∑ i : Fin N, pairColMean μ h (W i) +
                pairOverallMean μ h))) ^ 2 ∂νN
      = ∫ W : Fin N → X,
          ((N : ℝ)⁻¹ * ((N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j : Fin N,
            if i ≠ j then m (W i) (W j) else 0)) ^ 2 ∂νN := by
          apply integral_congr_ae
          filter_upwards with W
          rw [hEqW W]
    _ = ((N : ℝ)⁻¹) ^ 2 *
          ∫ W : Fin N → X, ((N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j : Fin N,
            if i ≠ j then m (W i) (W j) else 0) ^ 2 ∂νN := by
          have hpow : ∀ W : Fin N → X,
              ((N : ℝ)⁻¹ * ((N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j : Fin N,
                if i ≠ j then m (W i) (W j) else 0)) ^ 2 =
              ((N : ℝ)⁻¹) ^ 2 * ((N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j : Fin N,
                if i ≠ j then m (W i) (W j) else 0) ^ 2 := fun W => by ring
          simp_rw [hpow]
          exact integral_const_mul _ _
    _ ≤ ((N : ℝ)⁻¹) ^ 2 *
          (2 * ∫ p : X × X, (m p.1 p.2) ^ 2 ∂(μ.prod μ)) :=
          mul_le_mul_of_nonneg_left hT (sq_nonneg _)
    _ = ((N : ℝ)⁻¹) ^ 2 *
          (2 * ∫ p : X × X, (pairCenteredKernel μ h p.1 p.2) ^ 2 ∂(μ.prod μ)) := by
          rfl

end RieszChaos.ProofsB.E4Inc
