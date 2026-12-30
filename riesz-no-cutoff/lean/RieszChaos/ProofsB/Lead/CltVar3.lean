module

public import RieszChaos.ProofsB.Lead.CltVar2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

@[expose] public section

open MeasureTheory Finset Filter Topology
open scoped BigOperators

namespace RieszChaos.ProofsB

universe u

variable {X : Type u} [MeasurableSpace X]

/-- Coefficient of `G(Z a, Z b)` in the total conditional variance:
the number of `k` with `a < k` and `b < k`. -/
noncomputable def cltW {n : ℕ} (a b : Fin (n + 1)) : ℝ :=
  ∑ k : Fin (n + 1), if (a : ℕ) < (k : ℕ) ∧ (b : ℕ) < (k : ℕ) then (1 : ℝ) else 0

/-- The centred quadratic form `Σ = N⁻² ∑_{a,b} w_{ab} F_{ab}`. -/
noncomputable def cltSig {n : ℕ} (μ : Measure X) (H : X → X → ℝ) (Z : Fin (n + 1) → X) : ℝ :=
  (((n : ℝ) + 1)⁻¹) ^ 2 * ∑ a : Fin (n + 1), ∑ b : Fin (n + 1), cltW a b * cltF μ H a b Z

lemma cltW_nonneg {n : ℕ} (a b : Fin (n + 1)) : 0 ≤ cltW a b := by
  unfold cltW
  exact Finset.sum_nonneg fun k _ => by split_ifs <;> norm_num

lemma cltW_le {n : ℕ} (a b : Fin (n + 1)) : cltW a b ≤ (n : ℝ) + 1 := by
  unfold cltW
  calc ∑ k : Fin (n + 1), (if (a : ℕ) < (k : ℕ) ∧ (b : ℕ) < (k : ℕ) then (1 : ℝ) else 0)
      ≤ ∑ _k : Fin (n + 1), (1 : ℝ) :=
        Finset.sum_le_sum fun k _ => by split_ifs <;> norm_num
    _ = (n : ℝ) + 1 := by simp

section Sums

variable {μ : Measure X} [IsProbabilityMeasure μ] {H : X → X → ℝ}

/-- Expansion of the square of a finite sum under a probability measure. -/
lemma clt_int_sq_sum {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
    {ι : Type*} [Fintype ι] (f : ι → Ω → ℝ) (hf : ∀ i, Measurable (f i)) {C : ℝ}
    (hC : ∀ i ω, |f i ω| ≤ C) :
    ∫ ω, (∑ i, f i ω) ^ 2 ∂ν = ∑ i, ∑ j, ∫ ω, f i ω * f j ω ∂ν := by
  have hint : ∀ i j, Integrable (fun ω => f i ω * f j ω) ν := fun i j =>
    clt_integrable_bdd ((hf i).mul (hf j)) (C := C * C) (fun ω => by
      rw [abs_mul]
      exact mul_le_mul (hC i ω) (hC j ω) (abs_nonneg _) ((abs_nonneg _).trans (hC i ω)))
  simp only [sq, Finset.sum_mul_sum]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hint i j))]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [integral_finsetSum _ (fun j _ => hint i j)]

/-- Integrating the indicator sum over `k` and the pair sums. -/
lemma clt_sq_integral {n : ℕ} (hm : Measurable (Function.uncurry H)) {L : ℝ} (hL0 : 0 ≤ L)
    (hb : ∀ x y, |H x y| ≤ L) (k : Fin (n + 1)) (Z : Fin (n + 1) → X) :
    ∫ x, cltT (fun y => H y x) (k : ℕ) Z ^ 2 ∂μ =
      ∑ a : Fin (n + 1), ∑ b : Fin (n + 1),
        if (a : ℕ) < (k : ℕ) ∧ (b : ℕ) < (k : ℕ) then cltG μ H (Z a) (Z b) else 0 := by
  set f : Fin (n + 1) → X → ℝ := fun a x => if (a : ℕ) < (k : ℕ) then H (Z a) x else 0 with hfdef
  have hfm : ∀ a, Measurable (f a) := fun a => by
    simp only [hfdef]
    by_cases h : (a : ℕ) < (k : ℕ)
    · simp only [h, if_true]
      exact clt_meas_row hm (Z a)
    · simp only [h, if_false]
      exact measurable_const
  have hfb : ∀ a x, |f a x| ≤ L := fun a x => by
    simp only [hfdef]
    split_ifs
    · exact hb _ _
    · simpa using hL0
  have hcT : ∀ x, cltT (fun y => H y x) (k : ℕ) Z = ∑ a, f a x := fun x => rfl
  simp only [hcT]
  rw [clt_int_sq_sum f hfm hfb]
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
  simp only [hfdef]
  by_cases ha : (a : ℕ) < (k : ℕ) <;> by_cases hb' : (b : ℕ) < (k : ℕ) <;>
    simp [ha, hb', cltG]


/-- The diagonal count `∑_a w_{aa} = n(n+1)/2`. -/
lemma clt_sum_diag (n : ℕ) :
    ∑ a : Fin (n + 1), cltW (n := n) a a = ((n : ℝ) + 1) * (n : ℝ) / 2 := by
  have hW : ∀ a : Fin (n + 1), cltW (n := n) a a =
      ∑ k : Fin (n + 1), (if (a : ℕ) < (k : ℕ) then (1 : ℝ) else 0) := by
    intro a
    unfold cltW
    simp only [and_self]
  simp only [hW]
  have htri : ∀ a k : Fin (n + 1),
      ((if (a : ℕ) < (k : ℕ) then (1 : ℝ) else 0) + (if (k : ℕ) < (a : ℕ) then (1 : ℝ) else 0))
        + (if a = k then (1 : ℝ) else 0) = 1 := by
    intro a k
    rcases lt_trichotomy (a : ℕ) (k : ℕ) with h | h | h
    · have h1 : ¬ (k : ℕ) < (a : ℕ) := by omega
      have h2 : a ≠ k := fun e => by rw [e] at h; omega
      simp [h, h1, h2]
    · have h1 : a = k := Fin.ext h
      subst h1
      simp
    · have h1 : ¬ (a : ℕ) < (k : ℕ) := by omega
      have h2 : a ≠ k := fun e => by rw [e] at h; omega
      simp [h, h1, h2]
  have key : ∑ a : Fin (n + 1), ∑ k : Fin (n + 1),
      (((if (a : ℕ) < (k : ℕ) then (1 : ℝ) else 0) + (if (k : ℕ) < (a : ℕ) then (1 : ℝ) else 0))
        + (if a = k then (1 : ℝ) else 0)) = ((n : ℝ) + 1) * ((n : ℝ) + 1) := by
    simp only [htri]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    push_cast
    ring
  simp only [Finset.sum_add_distrib] at key
  have hBA : ∑ a : Fin (n + 1), ∑ k : Fin (n + 1), (if (k : ℕ) < (a : ℕ) then (1 : ℝ) else 0)
      = ∑ a : Fin (n + 1), ∑ k : Fin (n + 1), (if (a : ℕ) < (k : ℕ) then (1 : ℝ) else 0) :=
    Finset.sum_comm
  have hC : ∑ a : Fin (n + 1), ∑ k : Fin (n + 1), (if a = k then (1 : ℝ) else 0)
      = (n : ℝ) + 1 := by
    simp
  rw [hBA, hC] at key
  linarith

end Sums

end RieszChaos.ProofsB
