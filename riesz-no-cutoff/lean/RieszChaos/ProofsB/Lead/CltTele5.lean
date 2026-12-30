module

public import RieszChaos.ProofsB.Lead.CltTele4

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

/-- AM-GM for the cube: `|x|³ ≤ s x² + x⁴/(4s)` for `s > 0`. -/
lemma clt_cube_amgm {s : ℝ} (hs : 0 < s) (x : ℝ) :
    |x| ^ 3 ≤ s * x ^ 2 + x ^ 4 / (4 * s) := by
  have hx2 : |x| ^ 2 = x ^ 2 := sq_abs x
  have h3 : |x| ^ 3 = |x| * x ^ 2 := by rw [← hx2]; ring
  have e : (x ^ 2 - 2 * s * |x|) ^ 2 = x ^ 4 - 4 * s * |x| ^ 3 + 4 * s ^ 2 * x ^ 2 := by
    have : (x ^ 2 - 2 * s * |x|) ^ 2 = x ^ 4 - 4 * s * (|x| * x ^ 2) + 4 * s ^ 2 * |x| ^ 2 := by
      ring
    rw [this, hx2, ← h3]
  have key : 4 * s * |x| ^ 3 ≤ x ^ 4 + 4 * s ^ 2 * x ^ 2 := by
    nlinarith [sq_nonneg (x ^ 2 - 2 * s * |x|), e]
  have h2 : |x| ^ 3 ≤ (x ^ 4 + 4 * s ^ 2 * x ^ 2) / (4 * s) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  calc |x| ^ 3 ≤ (x ^ 4 + 4 * s ^ 2 * x ^ 2) / (4 * s) := h2
    _ = s * x ^ 2 + x ^ 4 / (4 * s) := by
      field_simp
      ring

/-- Square of the mean is at most the mean square of a bounded function, with `|·|`. -/
lemma clt_mean_abs_sq {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [IsProbabilityMeasure ν]
    {g : Y → ℝ} (hg : Measurable g) {C : ℝ} (hb : ∀ y, |g y| ≤ C) :
    (∫ y, |g y| ∂ν) ^ 2 ≤ ∫ y, g y ^ 2 ∂ν := by
  obtain ⟨m, hm⟩ : ∃ m, m = ∫ y, |g y| ∂ν := ⟨_, rfl⟩
  rw [← hm]
  have hi1 : Integrable (fun y => |g y|) ν := clt_integrable_bdd (continuous_abs.measurable.comp hg) (fun y => by
    rw [abs_abs]; exact hb y)
  have hi2 : Integrable (fun y => g y ^ 2) ν := clt_integrable_bdd (hg.pow_const 2) (C := C ^ 2)
    (fun y => by
      have := pow_le_pow_left₀ (abs_nonneg (g y)) (hb y) 2
      rw [sq_abs] at this
      rw [abs_of_nonneg (sq_nonneg _)]
      exact this)
  have hnn : 0 ≤ ∫ y, (|g y| - m) ^ 2 ∂ν := integral_nonneg fun y => sq_nonneg _
  have hexp : ∀ y, (|g y| - m) ^ 2 = g y ^ 2 - 2 * m * |g y| + m ^ 2 := fun y => by
    rw [← sq_abs (g y)]; ring
  simp only [hexp] at hnn
  have hI : ∫ y, (g y ^ 2 - 2 * m * |g y| + m ^ 2) ∂ν
      = ∫ y, g y ^ 2 ∂ν - 2 * m * ∫ y, |g y| ∂ν + m ^ 2 := by
    have hA : Integrable (fun y => g y ^ 2 - 2 * m * |g y|) ν :=
      hi2.sub (hi1.const_mul (2 * m))
    rw [integral_add hA (integrable_const _), integral_sub hi2 (hi1.const_mul (2 * m)),
      integral_const_mul]
    simp
  rw [hI, ← hm] at hnn
  nlinarith [hnn]

/-- Counting sum: adding the coordinate `k` to the first `k` terms. -/
lemma clt_sum_ite_succ {n : ℕ} (b : Fin (n + 1) → ℝ) (k : Fin (n + 1)) :
    ∑ j : Fin (n + 1), (if (j : ℕ) < (k : ℕ) + 1 then b j else 0)
      = ∑ j : Fin (n + 1), (if (j : ℕ) < (k : ℕ) then b j else 0) + b k := by
  have h : b k = ∑ j : Fin (n + 1), if j = k then b j else 0 := by simp
  rw [h, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hjk : j = k
  · subst hjk
    simp
  · have hne : (j : ℕ) ≠ (k : ℕ) := fun e => hjk (Fin.ext e)
    by_cases hlt : (j : ℕ) < (k : ℕ)
    · simp [hjk, hlt, (show (j : ℕ) < (k : ℕ) + 1 by omega)]
    · have h2 : ¬ ((j : ℕ) < (k : ℕ) + 1) := by omega
      simp [hjk, hlt, h2]

section Tele

variable {μ : Measure X} [IsProbabilityMeasure μ]
variable {n : ℕ}

/-- Telescoping over the coordinates, with the explicit sum of step bounds. -/
lemma clt_tele_partial {c t : ℝ} (hc : 0 ≤ c)
    {Xf Vk : Fin (n + 1) → (Fin (n + 1) → X) → ℝ}
    (hXm : ∀ k, Measurable (Xf k)) {CX : ℝ} (hCX0 : 0 ≤ CX) (hXb : ∀ k Z, |Xf k Z| ≤ CX)
    (hVm : ∀ k, Measurable (Vk k)) {CV : ℝ} (hVb : ∀ k Z, |Vk k Z| ≤ CV)
    (hVeq : ∀ k Z, Vk k Z = ∫ x, Xf k (Function.update Z k x) ^ 2 ∂μ)
    (hXc : ∀ k Z, ∫ x, Xf k (Function.update Z k x) ∂μ = 0)
    (hXlow : ∀ k j Z x, k < j → Xf k (Function.update Z j x) = Xf k Z)
    (hVlow : ∀ k j Z x, k ≤ j → Vk k (Function.update Z j x) = Vk k Z) (m : ℕ) (hm : m ≤ n + 1) :
    ‖(∫ Z, cltWf c t Xf Vk m Z ∂(Measure.pi fun _ : Fin (n + 1) => μ)) - 1‖
      ≤ ∑ j : Fin (n + 1), (if (j : ℕ) < m then
          Real.exp (t ^ 2 * c / 2) * Real.exp (t ^ 2 * c / 2) *
            (t ^ 4 / 2 * ∫ Z, Vk j Z ^ 2 ∂(Measure.pi fun _ : Fin (n + 1) => μ)
              + 4 * |t| ^ 3 * ∫ Z, |Xf j Z| ^ 3 ∂(Measure.pi fun _ : Fin (n + 1) => μ))
          else 0) := by
  induction m with
  | zero =>
    have h1 : ∀ Z, cltWf c t Xf Vk 0 Z = 1 := fun Z => by
      unfold cltWf
      simp [cltPS_zero]
    simp [h1]
  | succ m ih =>
    have hmn : m < n + 1 := by omega
    let k : Fin (n + 1) := ⟨m, hmn⟩
    have hkm : (k : ℕ) = m := rfl
    have hstep := clt_step (t := t) hc hXm hCX0 hXb hVm hVb hVeq hXc hXlow hVlow k
    have ih' := ih (by omega)
    have hk1 : (k : ℕ) + 1 = m + 1 := by rw [hkm]
    rw [hk1] at hstep
    rw [hkm] at hstep
    have hsum := clt_sum_ite_succ (fun j : Fin (n + 1) => Real.exp (t ^ 2 * c / 2) * Real.exp (t ^ 2 * c / 2) *
            (t ^ 4 / 2 * ∫ Z, Vk j Z ^ 2 ∂(Measure.pi fun _ : Fin (n + 1) => μ)
              + 4 * |t| ^ 3 * ∫ Z, |Xf j Z| ^ 3 ∂(Measure.pi fun _ : Fin (n + 1) => μ))) k
    rw [hkm] at hsum
    calc ‖(∫ Z, cltWf c t Xf Vk (m + 1) Z ∂(Measure.pi fun _ : Fin (n + 1) => μ)) - 1‖
        ≤ ‖(∫ Z, cltWf c t Xf Vk (m + 1) Z ∂(Measure.pi fun _ : Fin (n + 1) => μ))
            - ∫ Z, cltWf c t Xf Vk m Z ∂(Measure.pi fun _ : Fin (n + 1) => μ)‖
          + ‖(∫ Z, cltWf c t Xf Vk m Z ∂(Measure.pi fun _ : Fin (n + 1) => μ)) - 1‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ _ := by
          rw [hsum]
          linarith

end Tele

end RieszChaos.ProofsB
