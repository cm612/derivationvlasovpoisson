module

public import RieszChaos.ProofsB.SoftReverse.RvsLindSwap
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Group.Abs

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false

@[expose] public section

open MeasureTheory Set Function Finset

namespace RieszChaos.ProofsB

variable {X : Type*} [MeasurableSpace X] {N : ℕ}

/-- Hybrid family: the first `j` coordinates from `ν'`, the others from `ν`. -/
noncomputable def rvsHyb (ν ν' : Fin N → Measure X) (j : ℕ) : Fin N → Measure X :=
  fun i => if (i : ℕ) < j then ν' i else ν i

lemma rvsHyb_prob (ν ν' : Fin N → Measure X) [hν : ∀ i, IsProbabilityMeasure (ν i)]
    [hν' : ∀ i, IsProbabilityMeasure (ν' i)] (j : ℕ) :
    ∀ i, IsProbabilityMeasure (rvsHyb ν ν' j i) := by
  intro i
  unfold rvsHyb
  split_ifs
  · exact hν' i
  · exact hν i

lemma rvsHyb_zero (ν ν' : Fin N → Measure X) : rvsHyb ν ν' 0 = ν := by
  funext i
  simp [rvsHyb]

lemma rvsHyb_N (ν ν' : Fin N → Measure X) : rvsHyb ν ν' N = ν' := by
  funext i
  simp [rvsHyb, i.isLt]

lemma rvsHyb_self (ν ν' : Fin N → Measure X) (k : Fin N) :
    rvsHyb ν ν' k = Function.update (rvsHyb ν ν' k) k (ν k) := by
  funext i
  by_cases hi : i = k
  · subst hi
    simp [rvsHyb]
  · rw [Function.update_of_ne hi]

lemma rvsHyb_succ (ν ν' : Fin N → Measure X) (k : Fin N) :
    rvsHyb ν ν' ((k : ℕ) + 1) = Function.update (rvsHyb ν ν' k) k (ν' k) := by
  funext i
  by_cases hi : i = k
  · subst hi
    simp [rvsHyb]
  · have hne : (i : ℕ) ≠ k := fun h => hi (Fin.ext h)
    rw [Function.update_of_ne hi]
    simp only [rvsHyb]
    split_ifs with h1 h2 <;> first | rfl | (exfalso; omega)

/-- Measurability of the integral over the `k`-th coordinate. -/
lemma rvs_param_meas {G : (Fin N → X) → ℝ} (hG : Measurable G) (k : Fin N)
    (ρ : Measure X) [SFinite ρ] :
    StronglyMeasurable (fun x : Fin N → X => ∫ y, G (Function.update x k y) ∂ρ) := by
  have hf : StronglyMeasurable (fun p : (Fin N → X) × X => G (Function.update p.1 k p.2)) :=
    (hG.comp (rvs_measurable_update k)).stronglyMeasurable
  exact hf.integral_prod_right'

lemma rvs_param_bound {G : (Fin N → X) → ℝ} (k : Fin N) (C : ℝ)
    (hC : ∀ x, |G x| ≤ C) (x : Fin N → X) (ρ : Measure X) [IsProbabilityMeasure ρ] :
    |∫ y, G (Function.update x k y) ∂ρ| ≤ C := by
  have h := norm_integral_le_of_norm_le_const (μ := ρ) (f := fun y => G (Function.update x k y))
    (C := C) (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact hC _)
  simpa [Real.norm_eq_abs] using h

/-- Telescoping over the hybrid laws. -/
lemma rvs_tele (ν ν' : Fin N → Measure X) [∀ i, IsProbabilityMeasure (ν i)]
    [∀ i, IsProbabilityMeasure (ν' i)] (G : (Fin N → X) → ℝ) (hG : Measurable G) (C : ℝ)
    (hC : ∀ x, |G x| ≤ C) :
    |∫ x, G x ∂(Measure.pi ν) - ∫ x, G x ∂(Measure.pi ν')|
      ≤ ∑ k : Fin N, ∫ x, |∫ y, G (Function.update x k y) ∂(ν' k)
          - ∫ y, G (Function.update x k y) ∂(ν k)| ∂(Measure.pi (rvsHyb ν ν' k)) := by
  obtain ⟨H, hH⟩ : ∃ H : ℕ → ℝ, ∀ j, H j = ∫ x, G x ∂(Measure.pi (rvsHyb ν ν' j)) :=
    ⟨_, fun j => rfl⟩
  have hH0 : H 0 = ∫ x, G x ∂(Measure.pi ν) := by rw [hH, rvsHyb_zero]
  have hHN : H N = ∫ x, G x ∂(Measure.pi ν') := by rw [hH, rvsHyb_N]
  have hstep : ∀ k : Fin N, |H ((k : ℕ) + 1) - H k|
      ≤ ∫ x, |∫ y, G (Function.update x k y) ∂(ν' k)
          - ∫ y, G (Function.update x k y) ∂(ν k)| ∂(Measure.pi (rvsHyb ν ν' k)) := by
    intro k
    have : ∀ i, IsProbabilityMeasure (rvsHyb ν ν' k i) := rvsHyb_prob ν ν' k
    have hA := rvs_swap (rvsHyb ν ν' k) (ν' k) k G hG C hC
    have hB := rvs_swap (rvsHyb ν ν' k) (ν k) k G hG C hC
    rw [← rvsHyb_self] at hB
    rw [← rvsHyb_succ] at hA
    have hAi : Integrable (fun x : Fin N → X => ∫ y, G (Function.update x k y) ∂(ν' k))
        (Measure.pi (rvsHyb ν ν' k)) :=
      (integrable_const C).mono' (rvs_param_meas hG k (ν' k)).aestronglyMeasurable
        (ae_of_all _ fun x => by
          rw [Real.norm_eq_abs]
          exact rvs_param_bound k C hC x (ν' k))
    have hBi : Integrable (fun x : Fin N → X => ∫ y, G (Function.update x k y) ∂(ν k))
        (Measure.pi (rvsHyb ν ν' k)) :=
      (integrable_const C).mono' (rvs_param_meas hG k (ν k)).aestronglyMeasurable
        (ae_of_all _ fun x => by
          rw [Real.norm_eq_abs]
          exact rvs_param_bound k C hC x (ν k))
    have hdiff : H ((k : ℕ) + 1) - H k
        = ∫ x, (∫ y, G (Function.update x k y) ∂(ν' k)
          - ∫ y, G (Function.update x k y) ∂(ν k)) ∂(Measure.pi (rvsHyb ν ν' k)) := by
      rw [hH, hH, hA, hB, integral_sub hAi hBi]
    rw [hdiff]
    calc |∫ x, (∫ y, G (Function.update x k y) ∂(ν' k)
          - ∫ y, G (Function.update x k y) ∂(ν k)) ∂(Measure.pi (rvsHyb ν ν' k))|
        = ‖∫ x, (∫ y, G (Function.update x k y) ∂(ν' k)
          - ∫ y, G (Function.update x k y) ∂(ν k)) ∂(Measure.pi (rvsHyb ν ν' k))‖ :=
          (Real.norm_eq_abs _).symm
      _ ≤ ∫ x, ‖∫ y, G (Function.update x k y) ∂(ν' k)
          - ∫ y, G (Function.update x k y) ∂(ν k)‖ ∂(Measure.pi (rvsHyb ν ν' k)) :=
          norm_integral_le_integral_norm _
      _ = _ := by simp only [Real.norm_eq_abs]
  have key : |H N - H 0| ≤ ∑ k : Fin N, |H ((k : ℕ) + 1) - H k| := by
    have htel : H N - H 0 = ∑ j ∈ range N, (H (j + 1) - H j) :=
      (Finset.sum_range_sub H N).symm
    have hsum : ∑ j ∈ range N, |H (j + 1) - H j| = ∑ k : Fin N, |H ((k : ℕ) + 1) - H k| :=
      (Fin.sum_univ_eq_sum_range (fun j => |H (j + 1) - H j|) N).symm
    rw [htel, ← hsum]
    exact Finset.abs_sum_le_sum_abs _ _
  calc |∫ x, G x ∂(Measure.pi ν) - ∫ x, G x ∂(Measure.pi ν')|
      = |H N - H 0| := by rw [hH0, hHN, abs_sub_comm]
    _ ≤ ∑ k : Fin N, |H ((k : ℕ) + 1) - H k| := key
    _ ≤ _ := Finset.sum_le_sum fun k _ => hstep k

end RieszChaos.ProofsB
