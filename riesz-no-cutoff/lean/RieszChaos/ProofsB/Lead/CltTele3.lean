module

public import RieszChaos.ProofsB.Lead.CltTele2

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

section Tele

variable {n : ℕ}

/-- Sum over the first `m` coordinates. -/
noncomputable def cltPS (F : Fin (n + 1) → (Fin (n + 1) → X) → ℝ) (m : ℕ)
    (Z : Fin (n + 1) → X) : ℝ :=
  ∑ j : Fin (n + 1), if (j : ℕ) < m then F j Z else 0

/-- Stopping indicator: `1_k = [V_0 + ... + V_k ≤ c]`. -/
noncomputable def cltS (c : ℝ) (Vk : Fin (n + 1) → (Fin (n + 1) → X) → ℝ) (k : Fin (n + 1))
    (Z : Fin (n + 1) → X) : ℝ :=
  if cltPS Vk ((k : ℕ) + 1) Z ≤ c then 1 else 0

noncomputable def cltXp (c : ℝ) (Xf Vk : Fin (n + 1) → (Fin (n + 1) → X) → ℝ)
    (k : Fin (n + 1)) (Z : Fin (n + 1) → X) : ℝ :=
  cltS c Vk k Z * Xf k Z

noncomputable def cltVp (c : ℝ) (Vk : Fin (n + 1) → (Fin (n + 1) → X) → ℝ)
    (k : Fin (n + 1)) (Z : Fin (n + 1) → X) : ℝ :=
  cltS c Vk k Z * Vk k Z

/-- The stopped martingale product after the first `m` coordinates. -/
noncomputable def cltWf (c t : ℝ) (Xf Vk : Fin (n + 1) → (Fin (n + 1) → X) → ℝ) (m : ℕ)
    (Z : Fin (n + 1) → X) : ℂ :=
  Complex.exp (Complex.I * ((t * cltPS (cltXp c Xf Vk) m Z : ℝ) : ℂ))
    * ((Real.exp (t ^ 2 * cltPS (cltVp c Vk) m Z / 2) : ℝ) : ℂ)

lemma cltPS_zero (F : Fin (n + 1) → (Fin (n + 1) → X) → ℝ) (Z : Fin (n + 1) → X) :
    cltPS F 0 Z = 0 := by
  simp [cltPS]

lemma cltPS_succ (F : Fin (n + 1) → (Fin (n + 1) → X) → ℝ) (k : Fin (n + 1))
    (Z : Fin (n + 1) → X) :
    cltPS F ((k : ℕ) + 1) Z = cltPS F (k : ℕ) Z + F k Z := by
  unfold cltPS
  have h : F k Z = ∑ j : Fin (n + 1), if j = k then F j Z else 0 := by simp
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

lemma cltPS_nonneg {F : Fin (n + 1) → (Fin (n + 1) → X) → ℝ}
    (hF : ∀ j Z, 0 ≤ F j Z) (m : ℕ) (Z : Fin (n + 1) → X) : 0 ≤ cltPS F m Z :=
  Finset.sum_nonneg fun j _ => by
    split_ifs
    · exact hF _ _
    · exact le_refl _

lemma cltPS_congr (F : Fin (n + 1) → (Fin (n + 1) → X) → ℝ) (m : ℕ) (Z : Fin (n + 1) → X)
    (j : Fin (n + 1)) (x : X)
    (h : ∀ i : Fin (n + 1), (i : ℕ) < m → F i (Function.update Z j x) = F i Z) :
    cltPS F m (Function.update Z j x) = cltPS F m Z := by
  unfold cltPS
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : (i : ℕ) < m
  · simp only [hi, if_true]
    exact h i hi
  · simp only [hi, if_false]

lemma cltPS_meas (F : Fin (n + 1) → (Fin (n + 1) → X) → ℝ) (hF : ∀ j, Measurable (F j))
    (m : ℕ) : Measurable (cltPS F m) := by
  unfold cltPS
  refine Finset.measurable_sum _ fun j _ => ?_
  by_cases h : (j : ℕ) < m
  · simp only [h, if_true]
    exact hF j
  · simp only [h, if_false]
    exact measurable_const

/-- The stopped partial sums of the conditional variances stay below `c`. -/
lemma cltStop {c : ℝ} (hc : 0 ≤ c) {Vk : Fin (n + 1) → (Fin (n + 1) → X) → ℝ}
    (hVnn : ∀ k Z, 0 ≤ Vk k Z) (m : ℕ) : m ≤ n + 1 → ∀ Z : Fin (n + 1) → X,
      cltPS (cltVp c Vk) m Z ≤ c ∧
        (cltPS Vk m Z ≤ c → cltPS (cltVp c Vk) m Z = cltPS Vk m Z) := by
  induction m with
  | zero =>
    intro _ Z
    simp [cltPS_zero, hc]
  | succ m ih =>
    intro hm Z
    have hk : m < n + 1 := by omega
    let k : Fin (n + 1) := ⟨m, hk⟩
    have hkm : (k : ℕ) = m := rfl
    have hS : cltS c Vk k Z = if cltPS Vk (m + 1) Z ≤ c then 1 else 0 := rfl
    have hQ : cltPS (cltVp c Vk) (m + 1) Z = cltPS (cltVp c Vk) m Z + cltS c Vk k Z * Vk k Z :=
      cltPS_succ (cltVp c Vk) k Z
    have hP1 : cltPS Vk (m + 1) Z = cltPS Vk m Z + Vk k Z := cltPS_succ Vk k Z
    rw [hQ, hS]
    by_cases hP : cltPS Vk (m + 1) Z ≤ c
    · have hPm : cltPS Vk m Z ≤ c := by linarith [hVnn k Z]
      have hQm := (ih (by omega) Z).2 hPm
      rw [if_pos hP, one_mul, hQm, ← hP1]
      exact ⟨hP, fun _ => rfl⟩
    · rw [if_neg hP, zero_mul, add_zero]
      refine ⟨?_, fun h => absurd h hP⟩
      exact (ih (by omega) Z).1

lemma cltS_indep (c : ℝ) {Vk : Fin (n + 1) → (Fin (n + 1) → X) → ℝ}
    (hVlow : ∀ k j Z x, k ≤ j → Vk k (Function.update Z j x) = Vk k Z)
    (k j : Fin (n + 1)) (hkj : k ≤ j) (Z : Fin (n + 1) → X) (x : X) :
    cltS c Vk k (Function.update Z j x) = cltS c Vk k Z := by
  unfold cltS
  have h : cltPS Vk ((k : ℕ) + 1) (Function.update Z j x) = cltPS Vk ((k : ℕ) + 1) Z := by
    apply cltPS_congr
    intro i hi
    apply hVlow i j Z x
    have : (i : ℕ) ≤ (k : ℕ) := by omega
    exact le_trans (Fin.le_iff_val_le_val.mpr this) hkj
  rw [h]

lemma cltXp_indep (c : ℝ) {Xf Vk : Fin (n + 1) → (Fin (n + 1) → X) → ℝ}
    (hVlow : ∀ k j Z x, k ≤ j → Vk k (Function.update Z j x) = Vk k Z)
    (hXlow : ∀ k j Z x, k < j → Xf k (Function.update Z j x) = Xf k Z)
    (k j : Fin (n + 1)) (hkj : k < j) (Z : Fin (n + 1) → X) (x : X) :
    cltXp c Xf Vk k (Function.update Z j x) = cltXp c Xf Vk k Z := by
  unfold cltXp
  rw [cltS_indep c hVlow k j hkj.le Z x, hXlow k j Z x hkj]

lemma cltVp_indep (c : ℝ) {Vk : Fin (n + 1) → (Fin (n + 1) → X) → ℝ}
    (hVlow : ∀ k j Z x, k ≤ j → Vk k (Function.update Z j x) = Vk k Z)
    (k j : Fin (n + 1)) (hkj : k ≤ j) (Z : Fin (n + 1) → X) (x : X) :
    cltVp c Vk k (Function.update Z j x) = cltVp c Vk k Z := by
  unfold cltVp
  rw [cltS_indep c hVlow k j hkj Z x, hVlow k j Z x hkj]

/-- Each factor of `W_k` is unchanged when coordinate `k` is moved. -/
lemma cltWf_indep (c t : ℝ) {Xf Vk : Fin (n + 1) → (Fin (n + 1) → X) → ℝ}
    (hVlow : ∀ k j Z x, k ≤ j → Vk k (Function.update Z j x) = Vk k Z)
    (hXlow : ∀ k j Z x, k < j → Xf k (Function.update Z j x) = Xf k Z)
    (k : Fin (n + 1)) (Z : Fin (n + 1) → X) (x : X) :
    cltWf c t Xf Vk (k : ℕ) (Function.update Z k x) = cltWf c t Xf Vk (k : ℕ) Z := by
  unfold cltWf
  have h1 : cltPS (cltXp c Xf Vk) (k : ℕ) (Function.update Z k x) = cltPS (cltXp c Xf Vk) (k : ℕ) Z := by
    apply cltPS_congr
    intro i hi
    have hik : i < k := Fin.lt_iff_val_lt_val.mpr hi
    exact cltXp_indep c hVlow hXlow i k hik Z x
  have h2 : cltPS (cltVp c Vk) (k : ℕ) (Function.update Z k x) = cltPS (cltVp c Vk) (k : ℕ) Z := by
    apply cltPS_congr
    intro i hi
    have hik : i ≤ k := (Fin.lt_iff_val_lt_val.mpr hi).le
    exact cltVp_indep c hVlow i k hik Z x
  rw [h1, h2]

/-- The stopped product is bounded by `exp(t² c / 2)`. -/
lemma cltWf_norm {c : ℝ} (hc : 0 ≤ c) (t : ℝ) {Xf Vk : Fin (n + 1) → (Fin (n + 1) → X) → ℝ}
    (hVnn : ∀ k Z, 0 ≤ Vk k Z) (m : ℕ) (hm : m ≤ n + 1) (Z : Fin (n + 1) → X) :
    ‖cltWf c t Xf Vk m Z‖ ≤ Real.exp (t ^ 2 * c / 2) := by
  have hS0 : ∀ k Z, 0 ≤ cltS c Vk k Z := fun k Z => by
    unfold cltS; split_ifs <;> norm_num
  have hV0 : ∀ k Z, 0 ≤ cltVp c Vk k Z := fun k Z => mul_nonneg (hS0 k Z) (hVnn k Z)
  have hQ := (cltStop hc hVnn m hm Z).1
  have hQ0 : 0 ≤ cltPS (cltVp c Vk) m Z := cltPS_nonneg hV0 m Z
  have h1 : ‖Complex.exp (Complex.I * ((t * cltPS (cltXp c Xf Vk) m Z : ℝ) : ℂ))‖ = 1 := by
    rw [Complex.norm_exp]
    simp
  have h2 : ‖((Real.exp (t ^ 2 * cltPS (cltVp c Vk) m Z / 2) : ℝ) : ℂ)‖
      = Real.exp (t ^ 2 * cltPS (cltVp c Vk) m Z / 2) := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  unfold cltWf
  rw [norm_mul, h1, h2, one_mul]
  apply Real.exp_le_exp.mpr
  have ht : 0 ≤ t ^ 2 := sq_nonneg t
  nlinarith [mul_le_mul_of_nonneg_left hQ ht]

end Tele

end RieszChaos.ProofsB
