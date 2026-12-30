module

public import RieszChaos.Estimates.SignDefsPart1

@[expose] public section
namespace RieszChaos.ProofsB
open Asymptotics Filter

/-- Exponent of the large H in the two rows of the scales table. -/
noncomputable def cut_budget_exponent (row : ScalesRow) : ℝ :=
  if row.d = 0 then coulombOmega else 0

noncomputable def cut_budget (row : ScalesRow) (N : ℕ) : ℝ :=
  (N : ℝ) ^ cut_budget_exponent row

/-- All three discard costs save at least N^(-.008), including the short
distance cost in the Coulomb row. -/
theorem cut_discard_powers (row : ScalesRow) (hr : IsSignScaleRow row)
    {N : ℕ} (hN : 1 ≤ N) :
    let d := (row.d : ℝ)
    let U := (N:ℝ) ^ (cut_budget_exponent row - 1/125)
    Real.sqrt (N:ℝ) * signRstar row N ^ (1+d) ≤ U ∧
    (N:ℝ) * signRstar row N ^ (1+d) * signW row N ^ 4 ≤ U ∧
    (N:ℝ) * signA row N ^ (1+d) ≤ U := by
  intro d U
  have hn : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  have hp := zero_lt_one.trans_le hn
  have hpow (x : ℝ) : (N:ℝ) * (N:ℝ)^x = (N:ℝ)^(1+x) := by
    rw [Real.rpow_add hp, Real.rpow_one]
  unfold signRstar signW signA lengthScale U
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hp.le, ← Real.rpow_add hp, hpow,
    ← Real.rpow_mul_natCast hp.le, ← Real.rpow_add hp, ← Real.rpow_mul hp.le, hpow]
  refine ⟨Real.rpow_le_rpow_of_exponent_le hn ?_, Real.rpow_le_rpow_of_exponent_le hn ?_,
    Real.rpow_le_rpow_of_exponent_le hn ?_⟩
  all_goals
    unfold d
    rcases hr with rfl | rfl <;>
      norm_num [cut_budget_exponent,scalesRowSubcritical,scalesRowCoulomb,coulombOmega]

/-- The power comparison in eq:discard and the discarded distances below a. -/
theorem cut_discard_scale (row : ScalesRow) (hr : IsSignScaleRow row) :
    let d := (row.d : ℝ)
    IsLittlePower (fun N => Real.sqrt (N:ℝ) * signRstar row N ^ (1+d) +
      (N:ℝ) * signRstar row N ^ (1+d) * signW row N ^ 4) (cut_budget row) ∧
    IsLittlePower (fun N => (N:ℝ) * signA row N ^ (1+d)) (cut_budget row) := by
  intro d
  have aux (g : ℕ → ℝ) {C : ℝ}
      (hb : ∀ N : ℕ, 1 ≤ N → 0 ≤ g N ∧ g N ≤ C * (N:ℝ)^(cut_budget_exponent row - 1/125)) :
      IsLittlePower g (cut_budget row) := by
    refine ⟨1/125,by norm_num,IsBigO.of_bound C ?_⟩
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
    have hp : 0 < (N:ℝ) := by exact_mod_cast hN
    have he := hb N hN
    rw [Real.rpow_sub hp] at he
    simp only [Pi.div_apply, cut_budget, lengthScale, Real.norm_eq_abs]
    rw [abs_of_nonneg (div_nonneg he.1 (by positivity)), abs_of_nonneg (by positivity),
      div_le_iff₀ (by positivity), Real.rpow_neg hp.le]
    exact he.2.trans_eq (by ring)
  refine ⟨aux _ (C := 2) ?_, aux _ (C := 1) ?_⟩
  · intro N hN
    obtain ⟨h₁,h₂,_⟩ := cut_discard_powers row hr hN
    refine ⟨by unfold signRstar signW lengthScale; positivity, ?_⟩
    rw [two_mul]
    exact add_le_add h₁ h₂
  · intro N hN
    rw [one_mul]
    exact ⟨by unfold signA lengthScale; positivity, (cut_discard_powers row hr hN).2.2⟩

end RieszChaos.ProofsB
