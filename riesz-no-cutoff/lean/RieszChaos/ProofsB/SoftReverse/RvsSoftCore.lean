module

public import RieszChaos.ProofsB.SoftReverse.RvsSoftSeq
public import RieszChaos.ProofsB.SoftReverse.RvsSoftMono
public import RieszChaos.Soft.FractionTV
public import Mathlib.Topology.MetricSpace.Sequences
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Real.Pi.Bounds

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace RieszChaos.ProofsB

/-- Every real sequence in `[0,∞)` has a subsequence which either converges to a
finite limit `a ≥ 0` or tends to `+∞`. -/
lemma rvs_extract (z : ℕ → ℝ) (hz : ∀ j, 0 ≤ z j) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      ((∃ a : ℝ, 0 ≤ a ∧ Tendsto (fun j => z (ψ j)) atTop (𝓝 a)) ∨
        Tendsto (fun j => z (ψ j)) atTop atTop) := by
  by_cases hb : ∀ B : ℝ, ∃ᶠ j in atTop, B < z j
  · obtain ⟨φ, hφ, hP⟩ := Filter.extraction_forall_of_frequently
      (P := fun n j => (n : ℝ) < z j) (fun n => hb n)
    refine ⟨φ, hφ, Or.inr ?_⟩
    exact tendsto_atTop_mono (fun n => (hP n).le) tendsto_natCast_atTop_atTop
  · rw [not_forall] at hb
    obtain ⟨B, hB⟩ := hb
    rw [Filter.not_frequently] at hB
    set M : ℝ := max B 0 with hM
    have hev : ∀ᶠ j in atTop, z j ∈ Icc 0 M := by
      filter_upwards [hB] with j hj
      exact ⟨hz j, le_trans (le_of_not_gt hj) (le_max_left _ _)⟩
    obtain ⟨a, ha, φ, hφ, hlim⟩ := tendsto_subseq_of_frequently_bounded
      (s := Icc 0 M) (Metric.isBounded_Icc 0 M) hev.frequently
    rw [closure_Icc] at ha
    exact ⟨φ, hφ, Or.inl ⟨a, ha.1, hlim⟩⟩

/-- The regularised marginal size `κ_j = max (k_j) ⌈φ_j / log φ_j⌉`. -/
noncomputable def rvsKap (φ k : ℕ → ℕ) (j : ℕ) : ℕ :=
  max (k j) ⌈(φ j : ℝ) / Real.log (φ j)⌉₊

/-- The sequence `z_j = (κ_j/φ_j) √(ℓ_{φ_j} β(t_j))`. -/
noncomputable def rvsZ (σ : ℝ) (β : ℝ → ℝ) (φ k : ℕ → ℕ) (t : ℕ → ℝ) (j : ℕ) : ℝ :=
  ((rvsKap φ k j : ℝ) / (φ j : ℝ)) * Real.sqrt (softLogScale σ (φ j) * β (t j))

/-- The normal-term function `y ↦ 2Φ(y/√2) - 1` appearing in `softTVMainTerm`. -/
noncomputable def rvsG (y : ℝ) : ℝ :=
  2 * RieszChaos.Concentration.standardNormalCDF (y / Real.sqrt 2) - 1

lemma rvsG_continuous : Continuous rvsG := by
  unfold rvsG
  exact (continuous_const.mul (rvs_Phi_continuous.comp (continuous_id.div_const _))).sub
    continuous_const

/-- The normal term of `softTVMainTerm` is `rvsG` of the `x`-form of the argument. -/
lemma rvs_main_eq (σ : ℝ) (β : ℝ → ℝ) (N k : ℕ) (t : ℝ) :
    softTVMainTerm σ β N k t
      = rvsG (((k : ℝ) / (N : ℝ)) * Real.sqrt (softLogScale σ N * β t)) := by
  unfold softTVMainTerm rvsG
  rw [Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 2), mul_div_assoc]

lemma rvs_log_ge_one {n : ℕ} (hn : 3 ≤ n) : 1 ≤ Real.log (n : ℝ) := by
  have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have he := Real.exp_one_lt_d9
  norm_num at he
  exact (Real.le_log_iff_exp_le (by linarith)).2 (by linarith)

lemma rvs_one_le_div_log {n : ℕ} (hn : 3 ≤ n) : 1 ≤ (n : ℝ) / Real.log (n : ℝ) := by
  have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hl := rvs_log_ge_one hn
  have hle := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < n)
  exact (one_le_div (by linarith)).2 (by linarith)

lemma rvsKap_ge (φ k : ℕ → ℕ) (j : ℕ) : k j ≤ rvsKap φ k j := le_max_left _ _

lemma rvs_div_log_le_self {n : ℕ} (hn : 3 ≤ n) : (n : ℝ) / Real.log (n : ℝ) ≤ n :=
  div_le_self (by positivity) (rvs_log_ge_one hn)

lemma rvsKap_le (φ k : ℕ → ℕ) (j : ℕ) (hφ3 : 3 ≤ φ j) (hk : k j ≤ φ j) :
    rvsKap φ k j ≤ φ j :=
  max_le hk (Nat.ceil_le.2 (rvs_div_log_le_self hφ3))

lemma rvsKap_ceil_ge (φ k : ℕ → ℕ) (j : ℕ) :
    (φ j : ℝ) / Real.log (φ j) ≤ (rvsKap φ k j : ℝ) :=
  le_trans (Nat.le_ceil _) (Nat.cast_le.2 (le_max_right _ _))

lemma rvsKap_eq_ceil (φ k : ℕ → ℕ) (j : ℕ) (hne : rvsKap φ k j ≠ k j) :
    rvsKap φ k j = ⌈(φ j : ℝ) / Real.log (φ j)⌉₊ := by
  unfold rvsKap at *
  rcases le_total (k j) ⌈(φ j : ℝ) / Real.log (φ j)⌉₊ with h | h
  · exact max_eq_right h
  · exact absurd (max_eq_left h) hne

/-- The bound on `z_j` at indices where the regularisation is active: there
`κ_j/φ_j ≤ 2/log φ_j`, so `z_j ≤ 2 √(σB/log φ_j)`. -/
lemma rvsZ_le_of_ne {σ B : ℝ} {β : ℝ → ℝ} {φ k : ℕ → ℕ} {t : ℕ → ℝ} (j : ℕ)
    (hσ : 0 ≤ σ) (hB0 : 0 ≤ B) (hφ3 : 3 ≤ φ j) (hβB : β (t j) ≤ B)
    (hne : rvsKap φ k j ≠ k j) :
    rvsZ σ β φ k t j ≤ 2 * Real.sqrt (σ * B / Real.log (φ j)) := by
  have hφpos : (0 : ℝ) < φ j := by exact_mod_cast (by omega : 0 < φ j)
  have hL := rvs_log_ge_one hφ3
  have hL0 : 0 < Real.log (φ j : ℝ) := by linarith
  have hLne : Real.log (φ j : ℝ) ≠ 0 := hL0.ne'
  have hx1 := rvs_one_le_div_log hφ3
  have hceil : ((rvsKap φ k j : ℕ) : ℝ) ≤ 2 * ((φ j : ℝ) / Real.log (φ j)) := by
    rw [rvsKap_eq_ceil φ k j hne]
    have h1 := Nat.ceil_lt_add_one (div_nonneg hφpos.le hL0.le)
    linarith
  have hratio : (rvsKap φ k j : ℝ) / (φ j : ℝ) ≤ 2 / Real.log (φ j) := by
    rw [div_le_iff₀ hφpos]
    have e : 2 / Real.log (φ j : ℝ) * (φ j : ℝ) = 2 * ((φ j : ℝ) / Real.log (φ j)) := by ring
    rw [e]
    exact hceil
  have hℓ : softLogScale σ (φ j) = σ * Real.log (φ j : ℝ) := softLogScale_eq_mul_log (by omega)
  have hsq : Real.sqrt (softLogScale σ (φ j) * β (t j))
      ≤ Real.sqrt (σ * Real.log (φ j : ℝ) * B) := by
    apply Real.sqrt_le_sqrt
    rw [hℓ]
    exact mul_le_mul_of_nonneg_left hβB (mul_nonneg hσ hL0.le)
  have hprod : rvsZ σ β φ k t j
      ≤ (2 / Real.log (φ j : ℝ)) * Real.sqrt (σ * Real.log (φ j : ℝ) * B) := by
    unfold rvsZ
    exact mul_le_mul hratio hsq (Real.sqrt_nonneg _)
      (div_nonneg (by norm_num) hL0.le)
  have hkey : Real.sqrt (σ * Real.log (φ j : ℝ) * B)
      = Real.sqrt (σ * B / Real.log (φ j)) * Real.log (φ j) := by
    have e : σ * Real.log (φ j : ℝ) * B
        = (σ * B / Real.log (φ j)) * Real.log (φ j) ^ 2 := by
      field_simp
    rw [e, Real.sqrt_mul (div_nonneg (mul_nonneg hσ hB0) hL0.le), Real.sqrt_sq hL0.le]
  rw [hkey] at hprod
  have e2 : (2 / Real.log (φ j : ℝ)) * (Real.sqrt (σ * B / Real.log (φ j))
      * Real.log (φ j)) = 2 * Real.sqrt (σ * B / Real.log (φ j)) := by
    field_simp
  linarith [e2, hprod]

end RieszChaos.ProofsB
