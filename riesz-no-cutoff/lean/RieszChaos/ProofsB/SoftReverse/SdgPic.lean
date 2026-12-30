module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.Algebra.Order.Floor

/-! # Explicit Picard iterates for the Gronwall-type row bound (prefix `sdg_`, item (1) tool)

`Θ_n(h) = Σ_{k<n} (K h²)^k / k!` and `ε_n(h) = (K h²)^n / n!`. The Volterra step for the row norm
gives `F(h) ≤ C₀ h^q + K h ∫_0^h (C₀ σ^q Θ_n(σ) + M ε_n(σ)) dσ` and the iterates satisfy the same
recursion with `n+1`, so `F(h) ≤ C₀ h^q e^K` in the limit. No measurability of the unknown function is
needed: only explicit continuous iterates are integrated. -/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace RieszChaos.ProofsB

/-- `Θ_n(h) = Σ_{k<n} (K h²)^k / k!`. -/
noncomputable def sdgTh (K : ℝ) (n : ℕ) (h : ℝ) : ℝ :=
  ∑ i ∈ Finset.range n, (K * h ^ 2) ^ i / (i.factorial : ℝ)

/-- `ε_n(h) = (K h²)^n / n!`. -/
noncomputable def sdgEp (K : ℝ) (n : ℕ) (h : ℝ) : ℝ :=
  (K * h ^ 2) ^ n / (n.factorial : ℝ)

lemma sdg_int_sq_pow (K h : ℝ) (k : ℕ) :
    ∫ σ in (0 : ℝ)..h, (K * σ ^ 2) ^ k = K ^ k * (h ^ (2 * k + 1) / (2 * k + 1)) := by
  have e : ∀ σ : ℝ, (K * σ ^ 2) ^ k = K ^ k * σ ^ (2 * k) := fun σ => by
    rw [mul_pow, ← pow_mul]
  simp_rw [e]
  rw [intervalIntegral.integral_const_mul, integral_pow]
  congr 1
  push_cast
  simp

/-- The elementary inequality behind the induction step. -/
lemma sdg_key_ineq (K h : ℝ) (k : ℕ) (hK : 0 ≤ K) (hh : 0 ≤ h) :
    K * h * ∫ σ in (0 : ℝ)..h, (K * σ ^ 2) ^ k / (k.factorial : ℝ)
      ≤ (K * h ^ 2) ^ (k + 1) / ((k + 1).factorial : ℝ) := by
  have e : ∫ σ in (0 : ℝ)..h, (K * σ ^ 2) ^ k / (k.factorial : ℝ)
      = (∫ σ in (0 : ℝ)..h, (K * σ ^ 2) ^ k) / (k.factorial : ℝ) := by
    rw [intervalIntegral.integral_div]
  rw [e, sdg_int_sq_pow]
  have hf : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hfk : ((k + 1).factorial : ℝ) = ((k : ℝ) + 1) * (k.factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  rw [hfk]
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hpow : (K * h ^ 2) ^ (k + 1) = K ^ k * K * h ^ (2 * k + 2) := by
    rw [mul_pow, ← pow_mul, pow_succ, pow_succ]; ring
  have hpos : 0 ≤ K ^ k * (h ^ (2 * k + 1) / (2 * k + 1)) := by
    apply mul_nonneg (pow_nonneg hK k)
    apply div_nonneg (pow_nonneg hh _) (by positivity)
  rw [hpow]
  have hh2 : h ^ (2 * k + 2) = h * h ^ (2 * k + 1) := by ring
  have hKK : 0 ≤ K ^ k * h ^ (2 * k + 1) := mul_nonneg (pow_nonneg hK k) (pow_nonneg hh _)
  have hL : K * h * (K ^ k * (h ^ (2 * k + 1) / (2 * k + 1)) / (k.factorial : ℝ))
      = K ^ k * K * h ^ (2 * k + 2) / (2 * k + 1) / (k.factorial : ℝ) := by
    rw [hh2]; field_simp
  rw [hL]
  have hR : K ^ k * K * h ^ (2 * k + 2) / ((k : ℝ) + 1) / (k.factorial : ℝ)
      = K ^ k * K * h ^ (2 * k + 2) / (((k : ℝ) + 1) * (k.factorial : ℝ)) := by
    rw [div_div]
  rw [← hR]
  apply div_le_div_of_nonneg_right _ hf.le
  have hKh : 0 ≤ K ^ k * K * h ^ (2 * k + 2) := by
    have : 0 ≤ K ^ k * K * h ^ (2 * k + 2) := by positivity
    exact this
  apply div_le_div_of_nonneg_left hKh (by positivity)
  have : (k : ℝ) + 1 ≤ 2 * k + 1 := by linarith
  exact this

/-- Telescoping of the iterates: `Θ_{n+1}(h) = 1 + Σ_{k<n} (K h²)^{k+1}/(k+1)!`. -/
lemma sdg_th_succ (K h : ℝ) (n : ℕ) :
    sdgTh K (n + 1) h = 1 + ∑ k ∈ Finset.range n, (K * h ^ 2) ^ (k + 1) / ((k + 1).factorial : ℝ) := by
  unfold sdgTh
  rw [Finset.sum_range_succ', add_comm]
  congr 1
  simp

/-- Interval integral of a finite sum of continuous functions. -/
lemma sdg_int_sum (f : ℕ → ℝ → ℝ) (hf : ∀ k, Continuous (f k)) (n : ℕ) (a b : ℝ) :
    ∫ x in a..b, ∑ k ∈ Finset.range n, f k x = ∑ k ∈ Finset.range n, ∫ x in a..b, f k x := by
  induction n with
  | zero => simp
  | succ m ih =>
    simp only [Finset.sum_range_succ]
    rw [intervalIntegral.integral_add
      ((continuous_finsetSum _ fun k _ => hf k).intervalIntegrable a b) ((hf m).intervalIntegrable a b), ih]

lemma sdg_th_nonneg (K : ℝ) (hK : 0 ≤ K) (n : ℕ) (h : ℝ) : 0 ≤ sdgTh K n h :=
  Finset.sum_nonneg fun i _ => div_nonneg (pow_nonneg (mul_nonneg hK (sq_nonneg h)) i)
    (Nat.cast_nonneg _)

lemma sdg_ep_nonneg (K : ℝ) (hK : 0 ≤ K) (n : ℕ) (h : ℝ) : 0 ≤ sdgEp K n h :=
  div_nonneg (pow_nonneg (mul_nonneg hK (sq_nonneg h)) n) (Nat.cast_nonneg _)

/-- Continuity of the iterates in the time variable. -/
lemma sdg_th_cont (K : ℝ) (n : ℕ) : Continuous (fun h : ℝ => sdgTh K n h) := by
  unfold sdgTh; fun_prop

lemma sdg_ep_cont (K : ℝ) (n : ℕ) : Continuous (fun h : ℝ => sdgEp K n h) := by
  unfold sdgEp; fun_prop

/-- One induction step of the Picard scheme. -/
lemma sdg_pic_step (K C₀ M : ℝ) (q n : ℕ) (hK : 0 ≤ K) (hC₀ : 0 ≤ C₀) (hM : 0 ≤ M)
    {h : ℝ} (h0 : 0 ≤ h) :
    C₀ * h ^ q + K * h * ∫ σ in (0 : ℝ)..h,
        (C₀ * σ ^ q * sdgTh K n σ + M * sdgEp K n σ)
      ≤ C₀ * h ^ q * sdgTh K (n + 1) h + M * sdgEp K (n + 1) h := by
  have i1 : IntervalIntegrable (fun σ : ℝ => C₀ * (σ ^ q * sdgTh K n σ)) volume 0 h :=
    (((continuous_id.pow q).mul (sdg_th_cont K n)).const_mul C₀).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun σ : ℝ => M * sdgEp K n σ) volume 0 h :=
    ((sdg_ep_cont K n).const_mul M).intervalIntegrable _ _
  have hI1 : ∫ σ in (0 : ℝ)..h, (C₀ * σ ^ q * sdgTh K n σ + M * sdgEp K n σ)
      = C₀ * (∫ σ in (0 : ℝ)..h, σ ^ q * sdgTh K n σ) + M * (∫ σ in (0 : ℝ)..h, sdgEp K n σ) := by
    have e1 : ∫ σ in (0 : ℝ)..h, (C₀ * σ ^ q * sdgTh K n σ + M * sdgEp K n σ)
        = ∫ σ in (0 : ℝ)..h, (C₀ * (σ ^ q * sdgTh K n σ) + M * sdgEp K n σ) := by
      congr 1; funext σ; ring
    rw [e1, intervalIntegral.integral_add i1 i2, intervalIntegral.integral_const_mul C₀,
      intervalIntegral.integral_const_mul M]
  -- σ^q ≤ h^q on [0,h]
  have hq : ∫ σ in (0 : ℝ)..h, σ ^ q * sdgTh K n σ ≤ h ^ q * ∫ σ in (0 : ℝ)..h, sdgTh K n σ := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on h0
    · exact (by unfold sdgTh; fun_prop : Continuous fun σ : ℝ => σ ^ q * sdgTh K n σ).intervalIntegrable _ _
    · exact ((by unfold sdgTh; fun_prop : Continuous fun σ : ℝ => h ^ q * sdgTh K n σ)).intervalIntegrable _ _
    · intro σ hσ
      have hσ0 : 0 ≤ σ := hσ.1
      have hσh : σ ≤ h := hσ.2
      have hth := sdg_th_nonneg K hK n σ
      have hp : σ ^ q ≤ h ^ q := pow_le_pow_left₀ hσ0 hσh q
      have : h ^ q * sdgTh K n σ = h ^ q * sdgTh K n σ := rfl
      exact mul_le_mul_of_nonneg_right hp hth
  -- the two key estimates
  have hTh : K * h * ∫ σ in (0 : ℝ)..h, sdgTh K n σ ≤ sdgTh K (n + 1) h - 1 := by
    have e : ∫ σ in (0 : ℝ)..h, sdgTh K n σ
        = ∑ k ∈ Finset.range n, ∫ σ in (0 : ℝ)..h, (K * σ ^ 2) ^ k / (k.factorial : ℝ) := by
      unfold sdgTh
      exact sdg_int_sum (fun k σ => (K * σ ^ 2) ^ k / (k.factorial : ℝ))
        (fun k => by fun_prop) n 0 h
    rw [e, Finset.mul_sum, sdg_th_succ]
    simp only [add_sub_cancel_left]
    apply Finset.sum_le_sum
    intro k _
    exact sdg_key_ineq K h k hK h0
  have hEp : K * h * ∫ σ in (0 : ℝ)..h, sdgEp K n σ ≤ sdgEp K (n + 1) h := by
    have e : ∫ σ in (0 : ℝ)..h, sdgEp K n σ = ∫ σ in (0 : ℝ)..h, (K * σ ^ 2) ^ n / (n.factorial : ℝ) := rfl
    rw [e]
    exact sdg_key_ineq K h n hK h0
  -- assemble
  rw [hI1]
  have hA : K * h * (C₀ * ∫ σ in (0 : ℝ)..h, σ ^ q * sdgTh K n σ)
      ≤ C₀ * h ^ q * (sdgTh K (n + 1) h - 1) := by
    have h2 : K * h * (C₀ * ∫ σ in (0 : ℝ)..h, σ ^ q * sdgTh K n σ)
        ≤ K * h * (C₀ * (h ^ q * ∫ σ in (0 : ℝ)..h, sdgTh K n σ)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hq hC₀) (mul_nonneg hK h0)
    have h3 : K * h * (C₀ * (h ^ q * ∫ σ in (0 : ℝ)..h, sdgTh K n σ))
        = C₀ * h ^ q * (K * h * ∫ σ in (0 : ℝ)..h, sdgTh K n σ) := by ring
    rw [h3] at h2
    exact h2.trans (mul_le_mul_of_nonneg_left hTh (mul_nonneg hC₀ (pow_nonneg h0 q)))
  have hB : K * h * (M * ∫ σ in (0 : ℝ)..h, sdgEp K n σ) ≤ M * sdgEp K (n + 1) h := by
    have h3 : K * h * (M * ∫ σ in (0 : ℝ)..h, sdgEp K n σ)
        = M * (K * h * ∫ σ in (0 : ℝ)..h, sdgEp K n σ) := by ring
    rw [h3]
    exact mul_le_mul_of_nonneg_left hEp hM
  have hsplit : K * h * (C₀ * (∫ σ in (0 : ℝ)..h, σ ^ q * sdgTh K n σ) + M * (∫ σ in (0 : ℝ)..h, sdgEp K n σ))
      = K * h * (C₀ * (∫ σ in (0 : ℝ)..h, σ ^ q * sdgTh K n σ))
        + K * h * (M * (∫ σ in (0 : ℝ)..h, sdgEp K n σ)) := by ring
  have hfin : C₀ * h ^ q * sdgTh K (n + 1) h
      = C₀ * h ^ q + C₀ * h ^ q * (sdgTh K (n + 1) h - 1) := by ring
  rw [hsplit, hfin]
  linarith [hA, hB]

/-- The Picard limit: a bound valid for all iterates gives the exponential bound. -/
lemma sdg_pic_limit (K C₀ M : ℝ) (q : ℕ) (hK : 0 ≤ K) (hC₀ : 0 ≤ C₀) (hM : 0 ≤ M)
    {h F : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1)
    (hF : ∀ n : ℕ, F ≤ C₀ * h ^ q * sdgTh K n h + M * sdgEp K n h) :
    F ≤ C₀ * h ^ q * Real.exp K := by
  have hx : 0 ≤ K * h ^ 2 := mul_nonneg hK (sq_nonneg h)
  have hTh : ∀ n, sdgTh K n h ≤ Real.exp K := fun n => by
    refine (Real.sum_le_exp_of_nonneg hx n).trans (Real.exp_le_exp.mpr ?_)
    have hh2 : h ^ 2 ≤ 1 := by nlinarith
    calc K * h ^ 2 ≤ K * 1 := mul_le_mul_of_nonneg_left hh2 hK
      _ = K := mul_one K
  have hlim : Tendsto (fun n : ℕ => C₀ * h ^ q * Real.exp K + M * sdgEp K n h) atTop
      (𝓝 (C₀ * h ^ q * Real.exp K + M * 0)) := by
    apply Tendsto.const_add
    apply Tendsto.const_mul
    unfold sdgEp
    exact FloorSemiring.tendsto_pow_div_factorial_atTop (K * h ^ 2)
  rw [mul_zero, add_zero] at hlim
  refine ge_of_tendsto hlim (Filter.Eventually.of_forall fun n => ?_)
  refine (hF n).trans ?_
  have hpow : 0 ≤ C₀ * h ^ q := mul_nonneg hC₀ (pow_nonneg h0 q)
  have := mul_le_mul_of_nonneg_left (hTh n) hpow
  linarith [this]

end RieszChaos.ProofsB
