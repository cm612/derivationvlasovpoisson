module

public import ChaosF.Section7.OuterDefs

/-! # Local time coordinates for outer and auxiliary steps -/

@[expose] public section

namespace ChaosF.Proofs

open S7

private lemma out_group_outer_slot {N : ℕ} (T te : ℝ) (jo : ℕ)
    (hB : 0 < blockLen T N) (ho : 0 < outerLen T N)
    (hjo : jo < nSteps (outerLen T N) te) :
    let l := ⌊startOf (outerLen T N) jo / blockLen T N⌋₊
    l < nSteps (blockLen T N) te ∧
      startOf (blockLen T N) l ≤ startOf (outerLen T N) jo ∧
      endOf (outerLen T N) te jo ≤ endOf (blockLen T N) te l := by
  intro l
  have hcount : nOuter T N ≠ 0 := by
    intro hzero
    simp [outerLen, hzero] at ho
  have hpart : blockLen T N = (nOuter T N : ℝ) * outerLen T N := by
    unfold outerLen
    field_simp [show (nOuter T N : ℝ) ≠ 0 by exact_mod_cast hcount]
  have hstart : 0 ≤ startOf (outerLen T N) jo := by unfold startOf; positivity
  have hlower : startOf (blockLen T N) l ≤ startOf (outerLen T N) jo :=
    (le_div_iff₀ hB).mp (Nat.floor_le (div_nonneg hstart hB.le))
  have hupper : startOf (outerLen T N) jo < ((l : ℝ) + 1) * blockLen T N :=
    (div_lt_iff₀ hB).mp (Nat.lt_floor_add_one _)
  have hte : startOf (outerLen T N) jo < te := (lt_div_iff₀ ho).mp (Nat.lt_ceil.mp hjo)
  have hlast : ((jo : ℝ) + 1) * outerLen T N ≤ ((l : ℝ) + 1) * blockLen T N := by
    rw [hpart, ← mul_assoc] at hupper ⊢
    have hlt : (jo : ℝ) < ((l : ℝ) + 1) * (nOuter T N : ℝ) :=
      lt_of_mul_lt_mul_right hupper ho.le
    have hj : jo < (l + 1) * nOuter T N := by exact_mod_cast hlt
    exact mul_le_mul_of_nonneg_right
      (show (jo : ℝ) + 1 ≤ ((l : ℝ) + 1) * (nOuter T N : ℝ) by
        exact_mod_cast (Nat.succ_le_of_lt hj)) ho.le
  exact ⟨Nat.lt_ceil.mpr ((lt_div_iff₀ hB).mpr (hlower.trans_lt hte)), hlower,
    min_le_min hlast le_rfl⟩

/-- Every longer step is contained in its indexed block. Its radius, length
scale and inherited label set are the ones prescribed by its constructor. -/
theorem out_group_time {N : ℕ} (R : Run N) (E : Env) (Z : ℝ → Config N) (te : ℝ)
    (hB : 0 < blockLen E.T N) (ho : 0 < outerLen E.T N) (hi : 0 < innerLen E.T N)
    (J : Finset (Fin N)) (jo : ℕ) (I : Step N) (hI : IsLong R E Z te J jo I) :
    let l := ⌊startOf (outerLen E.T N) jo / blockLen E.T N⌋₊
    let D := R.block E Z te l
    l < nSteps (blockLen E.T N) te ∧ 0 ≤ I.a - D.t₀ ∧ I.b - D.t₀ ≤ D.tf ∧
      I.J = J ∧ I.d = scd1 N ∧ (I.h = sch1 N ∨ I.h = scHm N) := by
  intro l D
  have hjo : jo < nSteps (outerLen E.T N) te := by
    cases hI with
    | outer hj => exact hj
    | aux _ hj _ => exact hj
  obtain ⟨hl, hlo, hhi⟩ := out_group_outer_slot E.T te jo hB ho hjo
  cases hI with
  | outer _ =>
      exact ⟨hl, sub_nonneg.mpr hlo, sub_le_sub_right hhi _, rfl, rfl, Or.inl rfl⟩
  | aux k _ _ =>
      have hstart : D.t₀ ≤ (auxStep R E Z te J jo k).a := by
        change startOf (blockLen E.T N) l ≤
          startOf (outerLen E.T N) jo + (k : ℝ) * ((nAux E.T N : ℝ) * innerLen E.T N)
        exact hlo.trans (le_add_of_nonneg_right (by positivity))
      have hend : (auxStep R E Z te J jo k).b ≤ endOf (blockLen E.T N) te l :=
        (min_le_right _ _).trans hhi
      exact ⟨hl, sub_nonneg.mpr hstart, sub_le_sub_right hend _, rfl, rfl, Or.inr rfl⟩

end ChaosF.Proofs
