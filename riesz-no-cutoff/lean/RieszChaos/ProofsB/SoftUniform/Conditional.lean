module

public import RieszChaos.ProofsB.SoftUniform.KernelSymmetry

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory Finset Filter Topology
open scoped BigOperators ENNReal

namespace RieszChaos.ProofsB.SoftUniform

open RieszChaos
open RieszChaos.ProofsB.M2PairFourth

section KernelConditional

variable {μ : Measure Phase} [IsProbabilityMeasure μ] {H : Phase → Phase → ℝ}

/-- Bound for the pair-average square weighted by a single row-square coordinate. -/
lemma sun_integral_B_sq_mul_rowSq_succ_le
    (hHm : Measurable (Function.uncurry H))
    (hHsym : IsPointwiseSymmetricKernel H)
    (hHcent : IsSeparatelyCentred μ H)
    {L R : ℝ} (hL0 : 0 ≤ L) (hR0 : 0 ≤ R)
    (hSup : ∀ z z', |H z z'| ≤ L)
    (hRow : ∀ x, sun_rowSq μ H x ≤ R ^ 2) (m : ℕ) :
    ∫ Z : Config (m + 1),
        (pairKernelAverage H Z) ^ 2 * sun_rowSq μ H (Z 0)
          ∂(Measure.pi fun _ : Fin (m + 1) => μ)
      ≤ (kernelHSSq μ H) ^ 2 +
          ∫ x : Phase, (sun_rowSq μ H x) ^ 2 ∂μ := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · -- N = 1: the pair average vanishes
    simp
    have hK := sun_kernelHSSq_nonneg μ H
    have hJ : 0 ≤ ∫ x : Phase, (sun_rowSq μ H x) ^ 2 ∂μ :=
      integral_nonneg fun x => sq_nonneg _
    positivity
  · haveI hprob : IsProbabilityMeasure (Measure.pi fun _ : Fin m => μ) :=
      Measure.pi.instIsProbabilityMeasure _
    let νm : Measure (Fin m → Phase) := Measure.pi fun _ : Fin m => μ
    let r : Phase → ℝ := sun_rowSq μ H
    have hrm : Measurable r := sun_rowSq_measurable hHm
    have hrn : ∀ x, 0 ≤ r x := fun x => sun_rowSq_nonneg μ H x
    have hrb : ∀ x, |r x| ≤ R ^ 2 := by
      intro x; rw [abs_of_nonneg (hrn x)]; exact hRow x
    have hrint : Integrable r μ := sun_rowSq_integrable hHm hR0 hRow
    have hr2int : Integrable (fun x : Phase => (r x) ^ 2) μ :=
      sun_rowSq_sq_integrable hHm hR0 hRow
    have hKint : Integrable (fun rest : Fin m → Phase => (pairKernelAverage H rest) ^ 2) νm := by
      simpa [νm] using (integrable_pairKernelAverage_sq (μ := μ) (N := m)
        hHm ⟨L, hL0, hSup⟩)
    have hB_bd : ∀ rest : Fin m → Phase, |pairKernelAverage H rest| ≤ (m : ℝ) * L :=
      fun rest => pairKernelAverage_abs_le hSup rest
    -- integrability of the peeled integrand
    have hZ0m : Measurable (fun Z : Config (m + 1) => Z 0) := measurable_pi_apply 0
    have hBmZ : Measurable (fun Z : Config (m + 1) => pairKernelAverage H Z) :=
      measurable_pairKernelAverage hHm
    have hFint : Integrable (fun Z : Config (m + 1) =>
        (pairKernelAverage H Z) ^ 2 * sun_rowSq μ H (Z 0))
        (Measure.pi fun _ : Fin (m + 1) => μ) := by
      refine sun_integrable_mul_bounded (A := (((m + 1 : ℕ) : ℝ) * L) ^ 2)
        (B := R ^ 2) (hBmZ.pow_const 2) (hrm.comp hZ0m)
        (by positivity) (sq_nonneg R) ?_ ?_
      · intro Z
        rw [abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _)
          (pairKernelAverage_abs_le (N := m + 1) hSup Z) 2
      · intro Z
        have : (0 : ℝ) ≤ sun_rowSq μ H (Z 0) := hrn (Z 0)
        rw [abs_of_nonneg this]
        exact hRow (Z 0)
    rw [peel_integral m _ hFint]
    -- peel decomposition
    let B : (Fin m → Phase) → ℝ := fun rest => pairKernelAverage H rest
    let T : Phase × Config m → ℝ := fun p => ∑ i : Fin m, H p.1 (p.2 i)
    let S : Phase × Config m → ℝ := fun p => sun_rowSq μ H p.1
    have hBm : Measurable B := measurable_pairKernelAverage hHm
    have hTm : Measurable T := by
      refine Finset.measurable_sum _ (fun i _ => ?_)
      exact hHm.comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))
    have hSm : Measurable S := hrm.comp measurable_fst
    have hSb : ∀ p : Phase × Config m, |S p| ≤ R ^ 2 := fun p => hrb p.1
    have hBb : ∀ rest : Fin m → Phase, |B rest| ≤ (m : ℝ) * L := hB_bd
    have hTb : ∀ p : Phase × Config m, |T p| ≤ (m : ℝ) * L := by
      intro p
      calc |T p| ≤ ∑ i : Fin m, |H p.1 (p.2 i)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin m, L := Finset.sum_le_sum (fun i _ => hSup _ _)
        _ = (m : ℝ) * L := by simp
    let a : ℝ := (m : ℝ) / ((m : ℝ) + 1)
    let c : ℝ := 1 / ((m : ℝ) + 1)
    have ha0 : 0 ≤ a := by dsimp [a]; positivity
    have hc0 : 0 ≤ c := by dsimp [c]; positivity
    have hsplit : ∀ p : Phase × Config m,
        (pairKernelAverage H (Fin.cons (α := fun _ : Fin (m + 1) => Phase) p.1 p.2)) ^ 2 *
            sun_rowSq μ H (Fin.cons (α := fun _ : Fin (m + 1) => Phase) p.1 p.2 0) =
          a ^ 2 * ((B p.2) ^ 2 * S p) + 2 * a * c * (B p.2 * T p * S p) +
            c ^ 2 * ((T p) ^ 2 * S p) := by
      intro p
      rw [pairKernelAverage_cons_eq H p.1 p.2]
      change (a * pairKernelAverage H p.2 + c * T p) ^ 2 * S p =
        a ^ 2 * ((B p.2) ^ 2 * S p) + 2 * a * c * (B p.2 * T p * S p) +
          c ^ 2 * ((T p) ^ 2 * S p)
      simp only [B]
      ring
    simp_rw [hsplit]
    -- integrability of the three pieces
    have hmA : Integrable (fun p : Phase × Config m => a ^ 2 * ((B p.2) ^ 2 * S p))
        (μ.prod νm) := by
      refine (sun_integrable_mul_bounded (ν := μ.prod νm)
        (A := ((m : ℝ) * L) ^ 2) (B := R ^ 2)
        ((hBm.comp measurable_snd).pow_const 2) hSm
        (by positivity) (sq_nonneg R) ?_ hSb).const_mul _
      intro p
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hBb p.2) 2
    have hmC : Integrable (fun p : Phase × Config m => 2 * a * c * (B p.2 * T p * S p))
        (μ.prod νm) := by
      have hBC : Integrable (fun p : Phase × Config m => B p.2 * T p) (μ.prod νm) :=
        sun_integrable_mul_bounded (ν := μ.prod νm) (A := (m : ℝ) * L) (B := (m : ℝ) * L)
          (hBm.comp measurable_snd) hTm (by positivity) (by positivity)
          (fun p => hBb p.2) hTb
      have hprod : Integrable (fun p : Phase × Config m => (B p.2 * T p) * S p) (μ.prod νm) := by
        refine sun_integrable_mul_bounded (ν := μ.prod νm)
          (A := ((m : ℝ) * L) * ((m : ℝ) * L)) (B := R ^ 2)
          ((hBm.comp measurable_snd).mul hTm) hSm (by positivity) (sq_nonneg R) ?_ hSb
        intro p
        rw [abs_mul]
        exact mul_le_mul (hBb p.2) (hTb p) (abs_nonneg _) (by positivity)
      have hfun : (fun p : Phase × Config m => 2 * a * c * (B p.2 * T p * S p)) =
          fun p => (2 * a * c) * ((B p.2 * T p) * S p) := by
        funext p; ring
      rw [hfun]
      exact hprod.const_mul _
    have hmD : Integrable (fun p : Phase × Config m => c ^ 2 * ((T p) ^ 2 * S p))
        (μ.prod νm) := by
      refine (sun_integrable_mul_bounded (ν := μ.prod νm)
        (A := ((m : ℝ) * L) ^ 2) (B := R ^ 2)
        (hTm.pow_const 2) hSm (by positivity) (sq_nonneg R) ?_ hSb).const_mul _
      intro p
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hTb p) 2
    have hmAC : Integrable (fun p : Phase × Config m =>
        a ^ 2 * ((B p.2) ^ 2 * S p) + 2 * a * c * (B p.2 * T p * S p)) (μ.prod νm) :=
      hmA.add hmC
    have hmACD : Integrable (fun p : Phase × Config m =>
        a ^ 2 * ((B p.2) ^ 2 * S p) + 2 * a * c * (B p.2 * T p * S p) +
          c ^ 2 * ((T p) ^ 2 * S p)) (μ.prod νm) :=
      hmAC.add hmD
    rw [integral_add (f := fun p : Phase × Config m =>
          a ^ 2 * ((B p.2) ^ 2 * S p) + 2 * a * c * (B p.2 * T p * S p))
        (g := fun p : Phase × Config m => c ^ 2 * ((T p) ^ 2 * S p)) hmAC hmD,
      integral_add (f := fun p : Phase × Config m => a ^ 2 * ((B p.2) ^ 2 * S p))
        (g := fun p : Phase × Config m => 2 * a * c * (B p.2 * T p * S p)) hmA hmC]
    -- compute the three integrals
    have hIA : ∫ p : Phase × Config m, a ^ 2 * ((B p.2) ^ 2 * S p) ∂(μ.prod νm)
        = a ^ 2 * ((∫ rest : Fin m → Phase, (B rest) ^ 2 ∂νm) * ∫ x : Phase, r x ∂μ) := by
      rw [integral_const_mul]
      have hfun : (fun p : Phase × Config m => (B p.2) ^ 2 * S p) =
          fun p => S p * (B p.2) ^ 2 := by funext p; ring
      rw [hfun]
      have hprod := integral_prod_mul (μ := μ) (ν := νm)
        (fun x : Phase => r x) (fun rest : Fin m → Phase => (B rest) ^ 2)
      rw [show ∫ p : Phase × Config m, r p.1 * (B p.2) ^ 2 ∂(μ.prod νm)
          = (∫ x : Phase, r x ∂μ) * ∫ rest : Fin m → Phase, (B rest) ^ 2 ∂νm from hprod]
      ring
    have hIC : ∫ p : Phase × Config m, 2 * a * c * (B p.2 * T p * S p) ∂(μ.prod νm) = 0 := by
      have hfun : (fun p : Phase × Config m => 2 * a * c * (B p.2 * T p * S p)) =
          fun p => (2 * a * c) * ((B p.2 * T p) * S p) := by funext p; ring
      rw [hfun, integral_const_mul]
      have hBT : Integrable (fun p : Phase × Config m => (B p.2 * T p) * S p) (μ.prod νm) := by
        have hBC : Integrable (fun p : Phase × Config m => B p.2 * T p) (μ.prod νm) :=
          sun_integrable_mul_bounded (ν := μ.prod νm) (A := (m : ℝ) * L) (B := (m : ℝ) * L)
            (hBm.comp measurable_snd) hTm (by positivity) (by positivity)
            (fun p => hBb p.2) hTb
        refine sun_integrable_mul_bounded (ν := μ.prod νm)
          (A := ((m : ℝ) * L) * ((m : ℝ) * L)) (B := R ^ 2)
          ((hBm.comp measurable_snd).mul hTm) hSm (by positivity) (sq_nonneg R) ?_ hSb
        intro p
        rw [abs_mul]
        exact mul_le_mul (hBb p.2) (hTb p) (abs_nonneg _) (by positivity)
      have hprod := integral_prod (f := fun p : Phase × Config m => (B p.2 * T p) * S p) hBT
      rw [hprod]
      have hinner : ∀ x : Phase,
          ∫ rest : Config m, (B rest * T (x, rest)) * S (x, rest) ∂νm = 0 := by
        intro x
        have hfun' : (fun rest : Config m => (B rest * T (x, rest)) * S (x, rest)) =
            fun rest => r x * (pairKernelAverage H rest * (∑ i : Fin m, H x (rest i))) := by
          funext rest; dsimp only [S, T, r, B]; ring
        rw [hfun', integral_const_mul]
        have hU := sun_integral_pairAverage_mul_sum_eq_zero (μ := μ)
          hHm hHcent hL0 hSup (fun y : Phase => H x y)
          (sun_slice_H_measurable' hHm x) hL0 (fun y => hSup x y) (hHcent.1 x) m
        rw [hU, mul_zero]
      simp_rw [hinner]
      simp
    have hID : ∫ p : Phase × Config m, c ^ 2 * ((T p) ^ 2 * S p) ∂(μ.prod νm)
        = c ^ 2 * ((m : ℝ) * ∫ x : Phase, (r x) ^ 2 ∂μ) := by
      rw [integral_const_mul]
      have hfun : (fun p : Phase × Config m => (T p) ^ 2 * S p) =
          fun p => S p * (T p) ^ 2 := by funext p; ring
      rw [hfun]
      have hTS : Integrable (fun p : Phase × Config m => S p * (T p) ^ 2) (μ.prod νm) := by
        refine sun_integrable_mul_bounded (ν := μ.prod νm)
          (A := R ^ 2) (B := ((m : ℝ) * L) ^ 2)
          hSm (hTm.pow_const 2) (sq_nonneg R) (by positivity) hSb ?_
        intro p
        rw [abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hTb p) 2
      have hprod := integral_prod (f := fun p : Phase × Config m => S p * (T p) ^ 2) hTS
      rw [hprod]
      have hinner : ∀ x : Phase,
          ∫ rest : Config m, S (x, rest) * (T (x, rest)) ^ 2 ∂νm =
            (m : ℝ) * (r x) ^ 2 := by
        intro x
        have hfun' : (fun rest : Config m => S (x, rest) * (T (x, rest)) ^ 2) =
            fun rest => r x * ((∑ i : Fin m, H x (rest i)) * (∑ i : Fin m, H x (rest i))) := by
          funext rest; dsimp only [S, T, r]; ring
        rw [hfun', integral_const_mul]
        have hslice : Measurable (fun y : Phase => H x y) := sun_slice_H_measurable' hHm x
        have hsec := sun_iid_sum_mul_sum (μ := μ) (f := fun y : Phase => H x y)
          (g := fun y : Phase => H x y) hslice hslice hL0 hL0
          (fun y => hSup x y) (fun y => hSup x y) (hHcent.1 x) m
        have hr_eq : (∫ y : Phase, H x y * H x y ∂μ) = r x := by
          simp [r, sun_rowSq, sq]
        rw [hr_eq] at hsec
        have hsec' : ∫ rest : Config m,
            (∑ i : Fin m, H x (rest i)) * (∑ i : Fin m, H x (rest i)) ∂νm =
              (m : ℝ) * r x := by
          simpa [νm] using hsec
        rw [hsec']
        ring
      simp_rw [hinner]
      rw [integral_const_mul]
    -- K and J bounds
    have hB2 : ∫ rest : Fin m → Phase, (B rest) ^ 2 ∂νm =
        ((m : ℝ) - 1) * kernelHSSq μ H / (2 * (m : ℝ)) := by
      have h := secondMoment_pairKernelAverage (N := m) (by omega) (μ := μ)
        hHm ⟨L, hL0, hSup⟩ hHsym hHcent
      simpa [B, νm] using h
    have hrK : ∫ x : Phase, r x ∂μ = kernelHSSq μ H := by rfl
    have hJint : ∫ x : Phase, (sun_rowSq μ H x) ^ 2 ∂μ = ∫ x : Phase, (r x) ^ 2 ∂μ := rfl
    rw [hIA, hIC, hID, hB2, hrK]
    -- final scalar inequality
    have hKnn : 0 ≤ kernelHSSq μ H := sun_kernelHSSq_nonneg μ H
    have hJnn : 0 ≤ ∫ x : Phase, (sun_rowSq μ H x) ^ 2 ∂μ :=
      integral_nonneg fun x => sq_nonneg _
    have hcoefA : a ^ 2 * (((m : ℝ) - 1) * kernelHSSq μ H / (2 * (m : ℝ)) * kernelHSSq μ H) ≤
        (1 / 2 : ℝ) * (kernelHSSq μ H) ^ 2 := by
      have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
      have hcoef_le : a ^ 2 * (((m : ℝ) - 1) / (2 * (m : ℝ))) ≤ 1 / 2 := by
        dsimp [a]
        rw [div_pow]
        have hprod : (m : ℝ) ^ 2 / ((m : ℝ) + 1) ^ 2 * (((m : ℝ) - 1) / (2 * (m : ℝ)))
            = ((m : ℝ) * ((m : ℝ) - 1)) / (2 * ((m : ℝ) + 1) ^ 2) := by
          field_simp [hmpos.ne']
        rw [hprod, div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith [hmpos]
      have hK2 : 0 ≤ (kernelHSSq μ H) ^ 2 := sq_nonneg _
      calc a ^ 2 * (((m : ℝ) - 1) * kernelHSSq μ H / (2 * (m : ℝ)) * kernelHSSq μ H)
          = (a ^ 2 * (((m : ℝ) - 1) / (2 * (m : ℝ)))) * (kernelHSSq μ H) ^ 2 := by
              field_simp [hmpos.ne']
        _ ≤ (1 / 2 : ℝ) * (kernelHSSq μ H) ^ 2 :=
              mul_le_mul_of_nonneg_right hcoef_le hK2
    have hcoefD : c ^ 2 * ((m : ℝ) * ∫ x : Phase, (r x) ^ 2 ∂μ) ≤
        (1 / 4 : ℝ) * ∫ x : Phase, (r x) ^ 2 ∂μ := by
      have hcoef_le : c ^ 2 * (m : ℝ) ≤ 1 / 4 := by
        dsimp [c]
        have hcalc : (1 / ((m : ℝ) + 1)) ^ 2 * (m : ℝ) =
            (m : ℝ) / ((m : ℝ) + 1) ^ 2 := by
          field_simp [show (m : ℝ) + 1 ≠ 0 by positivity]
        rw [hcalc, div_le_iff₀ (by positivity : (0 : ℝ) < ((m : ℝ) + 1) ^ 2)]
        nlinarith [sq_nonneg ((m : ℝ) - 1)]
      calc c ^ 2 * ((m : ℝ) * ∫ x : Phase, (r x) ^ 2 ∂μ)
          = (c ^ 2 * (m : ℝ)) * ∫ x : Phase, (r x) ^ 2 ∂μ := by ring
        _ ≤ (1 / 4 : ℝ) * ∫ x : Phase, (r x) ^ 2 ∂μ :=
              mul_le_mul_of_nonneg_right hcoef_le hJnn
    have hcombine : a ^ 2 * (((m : ℝ) - 1) * kernelHSSq μ H / (2 * (m : ℝ)) * kernelHSSq μ H) +
        0 + c ^ 2 * ((m : ℝ) * ∫ x : Phase, (r x) ^ 2 ∂μ) ≤
        (kernelHSSq μ H) ^ 2 + ∫ x : Phase, (sun_rowSq μ H x) ^ 2 ∂μ := by
      nlinarith [hcoefA, hcoefD, hKnn, hJnn]
    simpa [hJint] using hcombine

end KernelConditional

end RieszChaos.ProofsB.SoftUniform
