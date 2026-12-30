module

public import RieszChaos.ProofsB.Lead.CltTele5
public import RieszChaos.ProofsB.Lead.CltVar5
public import RieszChaos.ProofsB.Lead.CltFourthSum
public import RieszChaos.Setting.Empirical
public import RieszChaos.Setting.Linearised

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

/-- Conditional increment `X_k = N⁻¹ ∑_{i<k} H(z_i, z_k)`, with `N = n + 1`. -/
noncomputable def cltXk {n : ℕ} (H : X → X → ℝ) (k : Fin (n + 1)) (Z : Fin (n + 1) → X) : ℝ :=
  (((n : ℝ) + 1)⁻¹) * cltY H k Z

/-- Conditional variance `V_k = ∫ X_k(z_0,…,x,…)² dμ(x)`. -/
noncomputable def cltVk {n : ℕ} (μ : Measure X) (H : X → X → ℝ) (k : Fin (n + 1))
    (Z : Fin (n + 1) → X) : ℝ :=
  ∫ x, cltXk H k (Function.update Z k x) ^ 2 ∂μ

section Concrete

variable {μ : Measure X} [IsProbabilityMeasure μ] {H : X → X → ℝ} {n : ℕ}

lemma clt_pke_eq {n : ℕ} (H : Phase → Phase → ℝ) (Z : Fin (n + 1) → Phase) :
    pairKernelAverage (N := n + 1) H Z = ∑ k : Fin (n + 1), cltXk H k Z := by
  unfold pairKernelAverage cltXk
  rw [← Finset.mul_sum]
  congr 1
  · push_cast; rfl
  unfold cltY
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
  simp only [Fin.lt_def]

lemma clt_cltY_upd (H : X → X → ℝ) (k : Fin (n + 1)) (Z : Fin (n + 1) → X) (x : X) :
    cltY H k (Function.update Z k x)
      = ∑ i : Fin (n + 1), (if (i : ℕ) < (k : ℕ) then H (Z i) x else 0) := by
  rw [cltY_update]
  rfl

lemma clt_xk_meas (hm : Measurable (Function.uncurry H)) (k : Fin (n + 1)) :
    Measurable (cltXk H k) :=
  measurable_const.mul (cltY_measurable hm k)

lemma clt_xk_bdd {L : ℝ} (hb : ∀ x y, |H x y| ≤ L) (hL0 : 0 ≤ L) (k : Fin (n + 1))
    (Z : Fin (n + 1) → X) : |cltXk H k Z| ≤ L := by
  unfold cltXk
  have hN : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [abs_mul, abs_of_pos (inv_pos.mpr hN)]
  calc ((n : ℝ) + 1)⁻¹ * |cltY H k Z| ≤ ((n : ℝ) + 1)⁻¹ * (((n : ℝ) + 1) * L) :=
        mul_le_mul_of_nonneg_left (cltY_abs_le hb hL0 k Z) (by positivity)
    _ = L := by field_simp

lemma clt_vk_meas (hm : Measurable (Function.uncurry H)) (k : Fin (n + 1)) :
    Measurable (cltVk μ H k) := by
  have hF : Measurable (fun p : (Fin (n + 1) → X) × X =>
      cltXk H k (Function.update p.1 k p.2) ^ 2) :=
    ((clt_xk_meas hm k).comp measurable_update').pow_const 2
  exact clt_meas_param hF

lemma clt_vk_bdd {L : ℝ} (hb : ∀ x y, |H x y| ≤ L) (hL0 : 0 ≤ L) (k : Fin (n + 1))
    (Z : Fin (n + 1) → X) : |cltVk μ H k Z| ≤ L ^ 2 := by
  unfold cltVk
  apply clt_inner_bdd
  intro x
  have := pow_le_pow_left₀ (abs_nonneg (cltXk H k (Function.update Z k x)))
    (clt_xk_bdd hb hL0 k (Function.update Z k x)) 2
  rw [sq_abs] at this
  rw [abs_of_nonneg (sq_nonneg _)]
  exact this

lemma clt_xk_centre (hc1 : ∀ z, ∫ z', H z z' ∂μ = 0) (hm : Measurable (Function.uncurry H))
    {L : ℝ} (hb : ∀ x y, |H x y| ≤ L) (hL0 : 0 ≤ L) (k : Fin (n + 1)) (Z : Fin (n + 1) → X) :
    ∫ x, cltXk H k (Function.update Z k x) ∂μ = 0 := by
  have hfun : ∀ x, cltXk H k (Function.update Z k x)
      = (((n : ℝ) + 1)⁻¹) * ∑ i : Fin (n + 1), (if (i : ℕ) < (k : ℕ) then H (Z i) x else 0) := by
    intro x
    unfold cltXk
    rw [clt_cltY_upd]
  simp_rw [hfun]
  have h0 : ∀ i : Fin (n + 1), ∫ x, (if (i : ℕ) < (k : ℕ) then H (Z i) x else 0) ∂μ = 0 := by
    intro i
    split_ifs
    · exact hc1 (Z i)
    · simp
  have hint : ∀ i ∈ (Finset.univ : Finset (Fin (n + 1))),
      Integrable (fun x => if (i : ℕ) < (k : ℕ) then H (Z i) x else 0) μ := by
    intro i _
    refine clt_integrable_bdd ?_ (C := L) (fun x => ?_)
    · by_cases h : (i : ℕ) < (k : ℕ)
      · simp only [h, if_true]
        exact clt_meas_row hm (Z i)
      · simp only [h, if_false]
        exact measurable_const
    · by_cases h : (i : ℕ) < (k : ℕ)
      · simp only [h, if_true]
        exact hb _ _
      · simp only [h, if_false, abs_zero]
        exact hL0
  rw [integral_const_mul, integral_finsetSum _ hint, Finset.sum_eq_zero (fun i _ => h0 i), mul_zero]

lemma clt_xk_lowk (k j : Fin (n + 1)) (hkj : k < j) (Z : Fin (n + 1) → X) (x : X) :
    cltXk H k (Function.update Z j x) = cltXk H k Z := by
  unfold cltXk cltY
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : (i : ℕ) < (k : ℕ)
  · have hij : i ≠ j := by
      intro e
      subst e
      have : (k : ℕ) < (i : ℕ) := hkj
      omega
    have hkj' : k ≠ j := ne_of_lt hkj
    simp only [hi, if_true, Function.update_of_ne hij, Function.update_of_ne hkj']
  · simp [hi]

lemma clt_vk_lowj (k j : Fin (n + 1)) (hkj : k ≤ j) (Z : Fin (n + 1) → X) (x : X) :
    cltVk μ H k (Function.update Z j x) = cltVk μ H k Z := by
  unfold cltVk
  rcases eq_or_lt_of_le hkj with h | hlt
  · subst h
    simp only [Function.update_idem]
  · have hcomm : ∀ y, cltXk H k (Function.update (Function.update Z j x) k y)
        = cltXk H k (Function.update Z k y) := fun y => by
      rw [Function.update_comm (ne_of_gt hlt)]
      exact clt_xk_lowk k j hlt _ x
    simp_rw [hcomm]

end Concrete

end RieszChaos.ProofsB
