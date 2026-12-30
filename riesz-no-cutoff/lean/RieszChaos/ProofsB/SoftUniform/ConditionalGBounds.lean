module

public import RieszChaos.ProofsB.SoftUniform.ConditionalG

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

section ConditionalG

variable {μ : Measure Phase} [IsProbabilityMeasure μ] {H : Phase → Phase → ℝ}

lemma sun_integral_B_sq_cons_two
    (hHm : Measurable (Function.uncurry H))
    (hHcent : IsSeparatelyCentred μ H)
    (hHsym : IsPointwiseSymmetricKernel H)
    {L R : ℝ} (hL0 : 0 ≤ L) (hR0 : 0 ≤ R)
    (hSup : ∀ z z', |H z z'| ≤ L)
    (hRow : ∀ x, sun_rowSq μ H x ≤ R ^ 2)
    (n : ℕ) (hn : 1 ≤ n) (y1 y2 : Phase) :
    ∫ rest : Config n,
        (pairKernelAverage H (Fin.cons (α := fun _ : Fin (n + 2) => Phase) y1
          (Fin.cons (α := fun _ : Fin (n + 1) => Phase) y2 rest))) ^ 2
          ∂(Measure.pi fun _ : Fin n => μ)
      = ((n : ℝ) / ((n : ℝ) + 2)) ^ 2 *
            (((n : ℝ) - 1) * kernelHSSq μ H / (2 * (n : ℝ)))
        + (1 / ((n : ℝ) + 2)) ^ 2 *
            ((H y1 y2) ^ 2 + (n : ℝ) * sun_rowSq μ H y1 +
              (n : ℝ) * sun_rowSq μ H y2 + 2 * (n : ℝ) * sun_G μ H y1 y2) := by
  haveI hprob : IsProbabilityMeasure (Measure.pi fun _ : Fin n => μ) :=
    Measure.pi.instIsProbabilityMeasure _
  let νn : Measure (Config n) := Measure.pi fun _ : Fin n => μ
  let B : Config n → ℝ := fun rest => pairKernelAverage H rest
  let S1 : Config n → ℝ := fun rest => ∑ i : Fin n, H y1 (rest i)
  let S2 : Config n → ℝ := fun rest => ∑ i : Fin n, H y2 (rest i)
  let E : Config n → ℝ := fun rest => H y1 y2 + S1 rest + S2 rest
  let b : ℝ := (n : ℝ) / ((n : ℝ) + 2)
  let d : ℝ := 1 / ((n : ℝ) + 2)
  have hb0 : 0 ≤ b := by dsimp [b]; positivity
  have hd0 : 0 ≤ d := by dsimp [d]; positivity
  have hBm : Measurable B := measurable_pairKernelAverage hHm
  have hS1m : Measurable S1 :=
    Finset.measurable_sum _ (fun i _ => (sun_slice_H_measurable' hHm y1).comp (measurable_pi_apply i))
  have hS2m : Measurable S2 :=
    Finset.measurable_sum _ (fun i _ => (sun_slice_H_measurable' hHm y2).comp (measurable_pi_apply i))
  have hEm : Measurable E := by
    have h1 : Measurable (fun rest : Config n => H y1 y2 + S1 rest) :=
      measurable_const.add hS1m
    exact h1.add hS2m
  have hBb : ∀ rest : Config n, |B rest| ≤ (n : ℝ) * L :=
    fun rest => pairKernelAverage_abs_le hSup rest
  have hS1b : ∀ rest : Config n, |S1 rest| ≤ (n : ℝ) * L := by
    intro rest
    calc |S1 rest| ≤ ∑ i : Fin n, |H y1 (rest i)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin n, L := Finset.sum_le_sum (fun i _ => hSup _ _)
      _ = (n : ℝ) * L := by simp
  have hS2b : ∀ rest : Config n, |S2 rest| ≤ (n : ℝ) * L := by
    intro rest
    calc |S2 rest| ≤ ∑ i : Fin n, |H y2 (rest i)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin n, L := Finset.sum_le_sum (fun i _ => hSup _ _)
      _ = (n : ℝ) * L := by simp
  have hEb : ∀ rest : Config n, |E rest| ≤ ((2 * n + 1 : ℕ) : ℝ) * L := by
    intro rest
    calc |E rest| ≤ |H y1 y2| + |S1 rest| + |S2 rest| := by
          dsimp [E]
          calc |H y1 y2 + S1 rest + S2 rest|
              ≤ |H y1 y2 + S1 rest| + |S2 rest| := abs_add_le _ _
            _ ≤ (|H y1 y2| + |S1 rest|) + |S2 rest| := by
                gcongr; exact abs_add_le _ _
            _ = |H y1 y2| + |S1 rest| + |S2 rest| := by ring
      _ ≤ L + (n : ℝ) * L + (n : ℝ) * L := by
          gcongr
          · exact hSup y1 y2
          · exact hS1b rest
          · exact hS2b rest
      _ = ((2 * n + 1 : ℕ) : ℝ) * L := by push_cast; ring
  -- the peeling identity
  have hBsplit : ∀ rest : Config n,
      pairKernelAverage H (Fin.cons (α := fun _ : Fin (n + 2) => Phase) y1
        (Fin.cons (α := fun _ : Fin (n + 1) => Phase) y2 rest)) =
        b * B rest + d * E rest := by
    intro rest
    rw [pairKernelAverage_cons_eq H y1 (Fin.cons y2 rest),
      pairKernelAverage_cons_eq H y2 rest]
    have hsum : (∑ i : Fin (n + 1), H y1 (Fin.cons (α := fun _ : Fin (n + 1) => Phase) y2 rest i))
        = H y1 y2 + S1 rest := by
      rw [Fin.sum_univ_succ]
      rfl
    rw [hsum]
    dsimp [b, d, B, E, S1, S2]
    have h1 : ((n : ℝ) + 1) ≠ 0 := by positivity
    have h2 : ((n : ℝ) + 2) ≠ 0 := by positivity
    field_simp [h1, h2]
    push_cast
    ring
  have hsq : ∀ rest : Config n,
      (pairKernelAverage H (Fin.cons (α := fun _ : Fin (n + 2) => Phase) y1
        (Fin.cons (α := fun _ : Fin (n + 1) => Phase) y2 rest))) ^ 2 =
        b ^ 2 * (B rest) ^ 2 + (2 * b * d) * (B rest * E rest) + d ^ 2 * (E rest) ^ 2 := by
    intro rest
    rw [hBsplit rest]
    ring
  simp_rw [hsq]
  -- integrability
  have hB2int : Integrable (fun rest : Config n => (B rest) ^ 2) νn := by
    simpa [B, νn] using (integrable_pairKernelAverage_sq (μ := μ) (N := n) hHm ⟨L, hL0, hSup⟩)
  have hE2int : Integrable (fun rest : Config n => (E rest) ^ 2) νn := by
    refine integrable_of_bounded_prob (ν := νn) (C := (((2 * n + 1 : ℕ) : ℝ) * L) ^ 2)
      (hEm.pow_const 2) (by positivity) (fun rest => ?_)
    rw [abs_of_nonneg (sq_nonneg _)]
    calc (E rest) ^ 2 = |E rest| ^ 2 := by rw [sq_abs]
      _ ≤ (((2 * n + 1 : ℕ) : ℝ) * L) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) (hEb rest) 2
  have hBEint : Integrable (fun rest : Config n => B rest * E rest) νn :=
    sun_integrable_mul_bounded (ν := νn) (A := (n : ℝ) * L)
      (B := ((2 * n + 1 : ℕ) : ℝ) * L) hBm hEm (by positivity) (by positivity) hBb hEb
  have hTB2 : Integrable (fun rest : Config n => b ^ 2 * (B rest) ^ 2) νn :=
    sun_integrable_const_mul' (b ^ 2) hB2int
  have hTBE : Integrable (fun rest : Config n => (2 * b * d) * (B rest * E rest)) νn :=
    sun_integrable_const_mul' (2 * b * d) hBEint
  have hTE2 : Integrable (fun rest : Config n => d ^ 2 * (E rest) ^ 2) νn :=
    sun_integrable_const_mul' (d ^ 2) hE2int
  have hT12 : Integrable (fun rest : Config n =>
      b ^ 2 * (B rest) ^ 2 + (2 * b * d) * (B rest * E rest)) νn := hTB2.add hTBE
  have hT123 : Integrable (fun rest : Config n =>
      b ^ 2 * (B rest) ^ 2 + (2 * b * d) * (B rest * E rest) +
        d ^ 2 * (E rest) ^ 2) νn := hT12.add hTE2
  rw [integral_add (f := fun rest : Config n =>
        b ^ 2 * (B rest) ^ 2 + (2 * b * d) * (B rest * E rest))
      (g := fun rest : Config n => d ^ 2 * (E rest) ^ 2) hT12 hTE2,
    integral_add (f := fun rest : Config n => b ^ 2 * (B rest) ^ 2)
      (g := fun rest : Config n => (2 * b * d) * (B rest * E rest)) hTB2 hTBE,
    integral_const_mul, integral_const_mul, integral_const_mul]
  -- evaluate the three integrals
  have hIntB2 : ∫ rest : Config n, (B rest) ^ 2 ∂νn =
      ((n : ℝ) - 1) * kernelHSSq μ H / (2 * (n : ℝ)) := by
    have h := secondMoment_pairKernelAverage (N := n) hn (μ := μ)
      hHm ⟨L, hL0, hSup⟩ hHsym hHcent
    simpa [B, νn] using h
  have hIntBE : ∫ rest : Config n, B rest * E rest ∂νn = 0 := by
    have h := sun_integral_pairAverage_mul_center_eq_zero (μ := μ)
      hHm hHcent hL0 hSup n y1 y2
    simpa [νn, B, E, S1, S2] using h
  have hIntE2 : ∫ rest : Config n, (E rest) ^ 2 ∂νn =
      (H y1 y2) ^ 2 + (n : ℝ) * sun_rowSq μ H y1 + (n : ℝ) * sun_rowSq μ H y2
        + 2 * (n : ℝ) * sun_G μ H y1 y2 := by
    have h := sun_integral_E_sq_eq (μ := μ) hHm hHcent hHsym hL0 hSup n y1 y2
    simpa [νn, E, S1, S2] using h
  rw [hIntB2, hIntBE, hIntE2]
  ring


lemma sun_pairKernelAverage_cons_two_zero (y1 y2 : Phase) (rest : Config 0) :
    pairKernelAverage H (Fin.cons (α := fun _ : Fin 2 => Phase) y1
      (Fin.cons (α := fun _ : Fin 1 => Phase) y2 rest)) = (1 / 2 : ℝ) * H y1 y2 := by
  rw [pairKernelAverage_cons_eq H y1 (Fin.cons y2 rest)]
  have h1 : pairKernelAverage H (Fin.cons (α := fun _ : Fin 1 => Phase) y2 rest) = 0 :=
    pairKernelAverage_one H _
  rw [h1]
  have hsum : (∑ i : Fin 1, H y1 (Fin.cons (α := fun _ : Fin 1 => Phase) y2 rest i))
      = H y1 y2 := by
    simp
  rw [hsum]
  norm_num

lemma sun_integral_B_sq_cons_two_all
    (hHm : Measurable (Function.uncurry H))
    (hHcent : IsSeparatelyCentred μ H)
    (hHsym : IsPointwiseSymmetricKernel H)
    {L R : ℝ} (hL0 : 0 ≤ L) (hR0 : 0 ≤ R)
    (hSup : ∀ z z', |H z z'| ≤ L)
    (hRow : ∀ x, sun_rowSq μ H x ≤ R ^ 2)
    (n : ℕ) (y1 y2 : Phase) :
    ∫ rest : Config n,
        (pairKernelAverage H (Fin.cons (α := fun _ : Fin (n + 2) => Phase) y1
          (Fin.cons (α := fun _ : Fin (n + 1) => Phase) y2 rest))) ^ 2
          ∂(Measure.pi fun _ : Fin n => μ)
      = ((n : ℝ) / ((n : ℝ) + 2)) ^ 2 *
            (if n = 0 then 0 else ((n : ℝ) - 1) * kernelHSSq μ H / (2 * (n : ℝ)))
        + (1 / ((n : ℝ) + 2)) ^ 2 *
            ((H y1 y2) ^ 2 + (n : ℝ) * sun_rowSq μ H y1 +
              (n : ℝ) * sun_rowSq μ H y2 + 2 * (n : ℝ) * sun_G μ H y1 y2) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · haveI hprob : IsProbabilityMeasure (Measure.pi fun _ : Fin 0 => μ) :=
      Measure.pi.instIsProbabilityMeasure _
    simp_rw [sun_pairKernelAverage_cons_two_zero]
    have hconst : (fun _rest : Config 0 => ((1 / 2 : ℝ) * H y1 y2) ^ 2) =
        fun _ => (1 / 4 : ℝ) * (H y1 y2) ^ 2 := by
      funext rest; ring
    rw [hconst]
    have hint : ∫ _rest : Config 0, ((1 / 4 : ℝ) * (H y1 y2) ^ 2)
        ∂(Measure.pi fun _ : Fin 0 => μ) = (1 / 4 : ℝ) * (H y1 y2) ^ 2 := by
      rw [integral_const]
      simp
    rw [hint]
    norm_num
  · have h := sun_integral_B_sq_cons_two (μ := μ) hHm hHcent hHsym hL0 hR0 hSup hRow
      n hn y1 y2
    have hif : (if n = 0 then (0 : ℝ) else ((n : ℝ) - 1) * kernelHSSq μ H / (2 * (n : ℝ)))
        = ((n : ℝ) - 1) * kernelHSSq μ H / (2 * (n : ℝ)) := by simp [Nat.ne_of_gt hn]
    rw [hif]
    exact h


end ConditionalG

end RieszChaos.ProofsB.SoftUniform
