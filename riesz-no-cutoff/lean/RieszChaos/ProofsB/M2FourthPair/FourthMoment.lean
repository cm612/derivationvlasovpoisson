module

public import RieszChaos.ProofsB.M2FourthPair.PairMomentsFourth
public import Mathlib.Analysis.MeanInequalities
public import RieszChaos.ProofsB.E4Inc.E4IncPhysRowPair

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory Finset Filter Topology
open scoped BigOperators ENNReal

namespace RieszChaos.ProofsB.M2PairFourth

open RieszChaos

/-- Decomposition of the pair average after peeling the first coordinate:
`B_{N+1}(x, rest) = (N/(N+1)) B_N(rest) + (1/(N+1)) ∑_i H x (rest i)`. -/
lemma pairKernelAverage_cons_eq {N : ℕ} (H : Phase → Phase → ℝ) (x : Phase)
    (rest : Fin N → Phase) :
    pairKernelAverage H (Fin.cons (α := fun _ : Fin (N + 1) => Phase) x rest) =
      ((N : ℝ) / ((N : ℝ) + 1)) * pairKernelAverage H rest +
        ((1 : ℝ) / ((N : ℝ) + 1)) * (∑ i : Fin N, H x (rest i)) := by
  have hsum_eq : (∑ i : Fin (N + 1), ∑ j : Fin (N + 1),
      if i < j then H (Fin.cons (α := fun _ : Fin (N + 1) => Phase) x rest i)
        (Fin.cons (α := fun _ : Fin (N + 1) => Phase) x rest j) else 0) =
      (∑ i : Fin N, H x (rest i)) +
        ∑ i : Fin N, ∑ j : Fin N,
          if i < j then H (rest i) (rest j) else 0 := by
    rw [Fin.sum_univ_succ]
    congr 1
    · -- i = 0
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [if_neg (by simp : ¬ (0 : Fin (N + 1)) < 0), zero_add]
      apply Finset.sum_congr rfl
      intro j _
      have hlt : (0 : Fin (N + 1)) < j.succ := by
        rw [Fin.lt_def]
        exact Nat.succ_pos _
      rw [if_pos hlt]
    · -- i = succ
      apply Finset.sum_congr rfl
      intro i _
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_succ, Fin.cons_zero]
      rw [if_neg (by
        rw [Fin.lt_def]
        simp : ¬ i.succ < (0 : Fin (N + 1))), zero_add]
      apply Finset.sum_congr rfl
      intro j _
      have hiff : i.succ < j.succ ↔ i < j := by
        constructor <;> intro h
        · simp only [Fin.lt_def, Fin.val_succ] at h ⊢; omega
        · simp only [Fin.lt_def, Fin.val_succ] at h ⊢; omega
      by_cases h : i < j
      · rw [if_pos (hiff.mpr h), if_pos h]
      · rw [if_neg (mt hiff.mp h), if_neg h]
  have hsumN : (∑ i : Fin N, ∑ j : Fin N,
      if i < j then H (rest i) (rest j) else 0) =
      (N : ℝ) * pairKernelAverage H rest := by
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp [pairKernelAverage]
    · have hNpos : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
      unfold pairKernelAverage
      rw [← mul_assoc, mul_inv_cancel₀ hNpos, one_mul]
  unfold pairKernelAverage
  rw [hsum_eq, hsumN]
  push_cast
  field_simp
  ring


lemma young_sqrt_le {E G c : ℝ} (hE : 0 ≤ E) (hG : 0 ≤ G) (hc : 0 < c) :
    Real.sqrt E * Real.sqrt G ≤ E / (2 * c) + c * G / 2 := by
  have h := Real.geom_mean_le_arith_mean2_weighted (w₁ := (1 / 2 : ℝ)) (w₂ := (1 / 2 : ℝ))
    (p₁ := E / c) (p₂ := c * G) (by norm_num) (by norm_num)
    (div_nonneg hE hc.le) (mul_nonneg hc.le hG) (by norm_num)
  have h1 : (E / c) ^ (1 / 2 : ℝ) = Real.sqrt (E / c) := by rw [Real.sqrt_eq_rpow]
  have h2 : (c * G) ^ (1 / 2 : ℝ) = Real.sqrt (c * G) := by rw [Real.sqrt_eq_rpow]
  rw [h1, h2] at h
  have hmul : Real.sqrt (E / c) * Real.sqrt (c * G) = Real.sqrt E * Real.sqrt G := by
    rw [← Real.sqrt_mul (div_nonneg hE hc.le)]
    rw [show (E / c) * (c * G) = E * G by field_simp [hc.ne']]
    exact Real.sqrt_mul hE G
  rw [hmul] at h
  have hrhs : (1 / 2 : ℝ) * (E / c) + (1 / 2 : ℝ) * (c * G) = E / (2 * c) + c * G / 2 := by ring
  rwa [hrhs] at h

lemma young_quarter_le {E G : ℝ} (hE : 0 ≤ E) (hG : 0 ≤ G) :
    E ^ (1 / 4 : ℝ) * G ^ (3 / 4 : ℝ) ≤ (E + 3 * G) / 4 := by
  have h := Real.geom_mean_le_arith_mean2_weighted (w₁ := (1 / 4 : ℝ)) (w₂ := (3 / 4 : ℝ))
    (p₁ := E) (p₂ := G) (by norm_num) (by norm_num) hE hG (by norm_num)
  have hrhs : (1 / 4 : ℝ) * E + (3 / 4 : ℝ) * G = (E + 3 * G) / 4 := by ring
  rwa [hrhs] at h

lemma step_coeff_J (N : ℕ) (hN : 1 ≤ N) :
    ((N : ℝ) / ((N : ℝ) + 1)) * 100 + 18 * ((N : ℝ) + 1)⁻¹ ^ 3 * (N : ℝ) ^ 2 ≤ 100 := by
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (N : ℝ) + 1 ≠ 0 := by positivity
  have h : 100 - (((N : ℝ) / ((N : ℝ) + 1)) * 100 + 18 * ((N : ℝ) + 1)⁻¹ ^ 3 * (N : ℝ) ^ 2) =
      (100 * ((N : ℝ) + 1) ^ 3 - (100 * (N : ℝ) * ((N : ℝ) + 1) ^ 2 + 18 * (N : ℝ) ^ 2)) /
        ((N : ℝ) + 1) ^ 3 := by
    field_simp [hN1]
  rw [← sub_nonneg]
  rw [h]
  refine div_nonneg ?_ (by positivity)
  nlinarith [sq_nonneg ((N : ℝ)), hN0]

lemma step_coeff_K (N : ℕ) (hN : 1 ≤ N) :
    ((N : ℝ) / ((N : ℝ) + 1)) * (100 * (N : ℝ) ^ (-(1 / 2 : ℝ))) +
        6 * ((N : ℝ) + 1)⁻¹ ^ 3 * (N : ℝ) ≤
      100 * ((N : ℝ) + 1) ^ (-(1 / 2 : ℝ)) := by
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by linarith
  have hsqrtN : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN0
  have hsqrtN1 : 0 < Real.sqrt ((N : ℝ) + 1) := Real.sqrt_pos.mpr hN1
  have hsqN : (Real.sqrt (N : ℝ)) ^ 2 = (N : ℝ) := Real.sq_sqrt hN0.le
  have hsqN1 : (Real.sqrt ((N : ℝ) + 1)) ^ 2 = (N : ℝ) + 1 := Real.sq_sqrt hN1.le
  have hNp1ne : ((N : ℝ) + 1) ≠ 0 := hN1.ne'
  rw [Real.rpow_neg hN0.le, Real.rpow_neg hN1.le]
  rw [show (N : ℝ) ^ (1 / 2 : ℝ) = Real.sqrt (N : ℝ) by rw [Real.sqrt_eq_rpow]]
  rw [show ((N : ℝ) + 1) ^ (1 / 2 : ℝ) = Real.sqrt ((N : ℝ) + 1) by rw [Real.sqrt_eq_rpow]]
  set a : ℝ := Real.sqrt (N : ℝ) with ha
  set b : ℝ := Real.sqrt ((N : ℝ) + 1) with hb
  have ha2 : a ^ 2 = (N : ℝ) := hsqN
  have hb2 : b ^ 2 = (N : ℝ) + 1 := hsqN1
  have ha0 : 0 < a := hsqrtN
  have hb0 : 0 < b := hsqrtN1
  have hsplit : 100 * b⁻¹ - (N : ℝ) / ((N : ℝ) + 1) * (100 * a⁻¹) =
      100 / ((a + b) * ((N : ℝ) + 1)) := by
    field_simp [hNp1ne, ha0.ne', hb0.ne', (by linarith : a + b ≠ 0)]
    nlinarith [ha2, hb2]
  have hrem : 0 ≤ 100 / ((a + b) * ((N : ℝ) + 1)) -
      6 * ((N : ℝ) + 1)⁻¹ ^ 3 * (N : ℝ) := by
    have hne : (a + b) * ((N : ℝ) + 1) ≠ 0 := by positivity
    have hne2 : ((N : ℝ) + 1) ≠ 0 := hNp1ne
    rw [show 100 / ((a + b) * ((N : ℝ) + 1)) -
        6 * ((N : ℝ) + 1)⁻¹ ^ 3 * (N : ℝ) =
        (100 * ((N : ℝ) + 1) ^ 2 - 6 * (N : ℝ) * (a + b)) /
          ((a + b) * ((N : ℝ) + 1) ^ 3) by
      field_simp [hne, hne2]]
    refine div_nonneg ?_ (by positivity)
    have hb_ge1 : 1 ≤ b := by nlinarith [hb2, hN0, hb0]
    have hb_le : b ≤ (N : ℝ) + 1 := by nlinarith [hb2, hb0, hb_ge1]
    have ha_le : a ≤ b := by
      rw [ha, hb]
      exact Real.sqrt_le_sqrt (by linarith)
    have hsum_le : a + b ≤ 2 * ((N : ℝ) + 1) := by linarith
    nlinarith [hsum_le, hN0]
  linarith [hsplit, hrem]

/-- Bound on the fourth moment of `∑ i, H x (rest i)` in the sliced
variable `rest`, integrated over `x`: elementary from `iid_sum_fourth`. -/
lemma integral_sum_pow_four_le
    {μ : Measure Phase} [IsProbabilityMeasure μ]
    {H : Phase → Phase → ℝ}
    (hHm : Measurable (Function.uncurry H))
    (hHcent : IsSeparatelyCentred μ H)
    {L : ℝ} (hL0 : 0 ≤ L) (hHb : ∀ z z', |H z z'| ≤ L)
    (N : ℕ) :
    ∫ p : Phase × (Fin N → Phase),
        (∑ i : Fin N, H p.1 (p.2 i)) ^ 4
        ∂(μ.prod (Measure.pi fun _ : Fin N => μ))
      ≤ (N : ℝ) * L ^ 2 * kernelHSSq μ H +
          3 * (N : ℝ) ^ 2 *
            ∫ x : Phase, (∫ y : Phase, (H x y) ^ 2 ∂μ) ^ 2 ∂μ := by
  haveI hprobN : IsProbabilityMeasure (Measure.pi fun _ : Fin N => μ) :=
    Measure.pi.instIsProbabilityMeasure _
  let νN : Measure (Fin N → Phase) := Measure.pi fun _ : Fin N => μ
  let νP : Measure (Phase × (Fin N → Phase)) := μ.prod νN
  let S : Phase × (Fin N → Phase) → ℝ := fun p => ∑ i : Fin N, H p.1 (p.2 i)
  have hSm : Measurable S := by
    refine Finset.measurable_sum _ (fun i _ => ?_)
    exact hHm.comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))
  have hSb : ∀ p : Phase × (Fin N → Phase), |S p| ≤ (N : ℝ) * L := by
    intro p
    calc |S p| = |∑ i : Fin N, H p.1 (p.2 i)| := rfl
      _ ≤ ∑ i : Fin N, |H p.1 (p.2 i)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin N, L := Finset.sum_le_sum (fun i _ => hHb _ _)
      _ = (N : ℝ) * L := by simp
  have hS4_int : Integrable (fun p : Phase × (Fin N → Phase) => (S p) ^ 4) νP := by
    refine integrable_of_bounded_prob (C := ((N : ℝ) * L) ^ 4) (hSm.pow_const 4)
      (by positivity) (fun p => ?_)
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hSb p) 4
  have hprod_eq : ∫ p : Phase × (Fin N → Phase), (S p) ^ 4 ∂νP =
      ∫ x : Phase, ∫ rest : Fin N → Phase, (S (x, rest)) ^ 4 ∂νN ∂μ :=
    integral_prod (fun p : Phase × (Fin N → Phase) => (S p) ^ 4) hS4_int
  let r : Phase → ℝ := fun x => ∫ y : Phase, (H x y) ^ 2 ∂μ
  have hr_nonneg : ∀ x, 0 ≤ r x := fun x => integral_nonneg fun y => sq_nonneg _
  have hslice_bound : ∀ x : Phase,
      ∫ rest : Fin N → Phase, (S (x, rest)) ^ 4 ∂νN ≤
        (N : ℝ) * L ^ 2 * r x + 3 * (N : ℝ) ^ 2 * (r x) ^ 2 := by
    intro x
    let fx : Phase → ℝ := fun y => H x y
    have hfx_meas : Measurable fx := by
      have hcomp := hHm.comp (((measurable_const : Measurable fun _ : Phase => x)).prodMk measurable_id)
      simpa [fx, Function.uncurry, Function.comp_def] using hcomp
    have hfx_bdd : ∀ y, |fx y| ≤ L := fun y => hHb x y
    have hfx_cent : ∫ y : Phase, fx y ∂μ = 0 := hHcent.1 x
    have hfour := iid_sum_fourth (μ := μ) (f := fx) hfx_meas hL0 hfx_bdd hfx_cent N
    have hS_eq_fx : ∀ rest : Fin N → Phase, S (x, rest) = ∑ i : Fin N, fx (rest i) := by
      intro rest; rfl
    have h_int_eq : ∫ rest : Fin N → Phase, (S (x, rest)) ^ 4 ∂νN =
        ∫ rest : Fin N → Phase, (∑ i : Fin N, fx (rest i)) ^ 4 ∂νN := by
      apply integral_congr_ae; filter_upwards with rest; rw [hS_eq_fx rest]
    have hfx2_int : Integrable (fun y : Phase => (fx y) ^ 2) μ := by
      refine integrable_of_bounded_prob (C := L ^ 2) (hfx_meas.pow_const 2) (sq_nonneg L) (fun y => ?_)
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hfx_bdd y) 2
    have hfx4_le : ∫ y : Phase, (fx y) ^ 4 ∂μ ≤ L ^ 2 * ∫ y : Phase, (fx y) ^ 2 ∂μ := by
      have hfx4_int : Integrable (fun y : Phase => (fx y) ^ 4) μ := by
        refine integrable_of_bounded_prob (C := L ^ 4) (hfx_meas.pow_const 4)
          (by positivity) (fun y => ?_)
        rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (fx y) ^ 4)]
        have h := pow_le_pow_left₀ (abs_nonneg (fx y)) (hfx_bdd y) 4
        rwa [← abs_pow, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (fx y) ^ 4)] at h
      calc ∫ y : Phase, (fx y) ^ 4 ∂μ
          ≤ ∫ y : Phase, L ^ 2 * (fx y) ^ 2 ∂μ := by
            refine integral_mono hfx4_int (hfx2_int.const_mul (L ^ 2)) (fun y => ?_)
            have hsqle : (fx y) ^ 2 ≤ L ^ 2 := by
              rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hfx_bdd y) 2
            nlinarith [sq_nonneg (fx y), hL0]
        _ = L ^ 2 * ∫ y : Phase, (fx y) ^ 2 ∂μ := integral_const_mul _ _
    have hmain := hfour
    have hcoef : 3 * (N : ℝ) * ((N : ℝ) - 1) ≤ 3 * (N : ℝ) ^ 2 := by
      have hNnonneg : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
      nlinarith
    have hr2_nonneg : 0 ≤ (r x) ^ 2 := sq_nonneg _
    have hr_eq_fx : r x = ∫ y : Phase, (fx y) ^ 2 ∂μ := rfl
    have hstep1 : (N : ℝ) * ∫ y : Phase, (fx y) ^ 4 ∂μ +
        3 * (N : ℝ) * ((N : ℝ) - 1) * (∫ y : Phase, (fx y) ^ 2 ∂μ) ^ 2 ≤
        (N : ℝ) * (L ^ 2 * ∫ y : Phase, (fx y) ^ 2 ∂μ) +
          3 * (N : ℝ) ^ 2 * (∫ y : Phase, (fx y) ^ 2 ∂μ) ^ 2 := by
      have hNnn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
      have h1 : (N : ℝ) * ∫ y : Phase, (fx y) ^ 4 ∂μ ≤
          (N : ℝ) * (L ^ 2 * ∫ y : Phase, (fx y) ^ 2 ∂μ) :=
        mul_le_mul_of_nonneg_left hfx4_le hNnn
      have h2 : 3 * (N : ℝ) * ((N : ℝ) - 1) * (∫ y : Phase, (fx y) ^ 2 ∂μ) ^ 2 ≤
          3 * (N : ℝ) ^ 2 * (∫ y : Phase, (fx y) ^ 2 ∂μ) ^ 2 :=
        mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)
      linarith
    calc ∫ rest : Fin N → Phase, (S (x, rest)) ^ 4 ∂νN
        = (N : ℝ) * ∫ y : Phase, (fx y) ^ 4 ∂μ +
            3 * (N : ℝ) * ((N : ℝ) - 1) * (∫ y : Phase, (fx y) ^ 2 ∂μ) ^ 2 :=
            h_int_eq.trans hmain
      _ ≤ (N : ℝ) * (L ^ 2 * ∫ y : Phase, (fx y) ^ 2 ∂μ) +
            3 * (N : ℝ) ^ 2 * (∫ y : Phase, (fx y) ^ 2 ∂μ) ^ 2 := hstep1
      _ = (N : ℝ) * L ^ 2 * r x + 3 * (N : ℝ) ^ 2 * (r x) ^ 2 := by
          rw [hr_eq_fx]; ring
  have hrm : Measurable r := by
    have hHm2 : Measurable (fun p : Phase × Phase => (H p.1 p.2) ^ 2) := hHm.pow_const 2
    have h := (hHm2.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable
    simpa [r] using h
  have hr_le_L2 : ∀ x, r x ≤ L ^ 2 := by
    intro x
    let fx : Phase → ℝ := fun y => H x y
    have hfx_meas : Measurable fx := by
      have hcomp := hHm.comp (((measurable_const : Measurable fun _ : Phase => x)).prodMk measurable_id)
      simpa [fx, Function.uncurry, Function.comp_def] using hcomp
    have hfx2_int : Integrable (fun y : Phase => (fx y) ^ 2) μ := by
      refine integrable_of_bounded_prob (C := L ^ 2) (hfx_meas.pow_const 2) (sq_nonneg L) (fun y => ?_)
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hHb x y) 2
    calc r x = ∫ y : Phase, (fx y) ^ 2 ∂μ := rfl
      _ ≤ ∫ _y : Phase, L ^ 2 ∂μ := by
          refine integral_mono hfx2_int (integrable_const (L ^ 2)) (fun y => ?_)
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hHb x y) 2
      _ = L ^ 2 := by simp [integral_const, probReal_univ]
  have hr2_int : Integrable (fun x : Phase => (r x) ^ 2) μ := by
    refine integrable_of_bounded_prob (C := (L ^ 2) ^ 2) (hrm.pow_const 2)
      (sq_nonneg _) (fun x => ?_)
    rw [abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (hr_nonneg x) (hr_le_L2 x) 2
  have hr_int : Integrable r μ := by
    refine integrable_of_bounded_prob (C := L ^ 2) hrm (sq_nonneg L) (fun x => ?_)
    rw [abs_of_nonneg (hr_nonneg x)]
    exact hr_le_L2 x
  have hR_int : Integrable (fun x : Phase => (N : ℝ) * L ^ 2 * r x +
      3 * (N : ℝ) ^ 2 * (r x) ^ 2) μ :=
    (hr_int.const_mul ((N : ℝ) * L ^ 2)).add (hr2_int.const_mul (3 * (N : ℝ) ^ 2))
  have hslice_int : Integrable (fun x : Phase =>
      ∫ rest : Fin N → Phase, (S (x, rest)) ^ 4 ∂νN) μ := by
    have hswap := hS4_int.integral_prod_left
    simpa [νP, νN, S] using hswap
  have h_int_le := integral_mono hslice_int hR_int hslice_bound
  calc ∫ p : Phase × (Fin N → Phase), (S p) ^ 4 ∂νP
      = ∫ x : Phase, ∫ rest : Fin N → Phase, (S (x, rest)) ^ 4 ∂νN ∂μ := hprod_eq
    _ ≤ ∫ x : Phase, ((N : ℝ) * L ^ 2 * r x + 3 * (N : ℝ) ^ 2 * (r x) ^ 2) ∂μ := h_int_le
    _ = (N : ℝ) * L ^ 2 * (∫ x : Phase, r x ∂μ) +
          3 * (N : ℝ) ^ 2 * (∫ x : Phase, (r x) ^ 2 ∂μ) := by
        rw [integral_add (hr_int.const_mul _) (hr2_int.const_mul _),
          integral_const_mul, integral_const_mul]
    _ = (N : ℝ) * L ^ 2 * kernelHSSq μ H +
          3 * (N : ℝ) ^ 2 * (∫ x : Phase, (∫ y : Phase, (H x y) ^ 2 ∂μ) ^ 2 ∂μ) := by
        rfl

end RieszChaos.ProofsB.M2PairFourth
