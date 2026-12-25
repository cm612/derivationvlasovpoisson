module

public import ChaosF.Section7.OuterDefs

/-! # Time bounds for outer and auxiliary steps -/

@[expose] public section

namespace ChaosF.Proofs

open S7

/-- Every outer and auxiliary step lies within the time window and its nominal length. -/
theorem out_allowance_time {N : ℕ} (R : Run N) (E : Env) (Z : ℝ → Config N) (te : ℝ)
    (hT : te ≤ E.T) (h₁ : 0 < outerLen E.T N) (h₂ : outerLen E.T N ≤ sch1 N)
    (h₃ : 0 < innerLen E.T N) (J : Finset (Fin N)) (jo : ℕ) (I : Step N)
    (hI : IsLong R E Z te J jo I) : I.InTime E.T := by
  have hstart : 0 ≤ startOf (outerLen E.T N) jo := by
    unfold startOf
    positivity
  have hstop : endOf (outerLen E.T N) te jo ≤ E.T :=
    (min_le_right _ _).trans hT
  cases hI with
  | outer hjo =>
      have hlt : (jo : ℝ) < te / outerLen E.T N := (Nat.lt_ceil).mp hjo
      have hlt' : (jo : ℝ) * outerLen E.T N < te := (lt_div_iff₀ h₁).mp hlt
      refine ⟨hstart, ?_, hstop, ?_⟩
      · change (jo : ℝ) * outerLen E.T N ≤ min (((jo : ℝ) + 1) * outerLen E.T N) te
        exact le_min (by rw [add_mul, one_mul]; linarith) hlt'.le
      · change min (((jo : ℝ) + 1) * outerLen E.T N) te -
          (jo : ℝ) * outerLen E.T N ≤ sch1 N
        calc
          _ ≤ ((jo : ℝ) + 1) * outerLen E.T N - (jo : ℝ) * outerLen E.T N :=
            sub_le_sub_right (min_le_left _ _) _
          _ = outerLen E.T N := by ring
          _ ≤ _ := h₂
  | aux k _ hab =>
      let ℓ := (nAux E.T N : ℝ) * innerLen E.T N
      let s := startOf (outerLen E.T N) jo
      have hℓ : 0 ≤ ℓ := mul_nonneg (Nat.cast_nonneg _) h₃.le
      have hHm : 0 ≤ scHm N := Real.rpow_nonneg (Nat.cast_nonneg N) _
      have hℓm : ℓ ≤ scHm N := (le_div_iff₀ h₃).mp (Nat.floor_le (div_nonneg hHm h₃.le))
      refine ⟨?_, hab.le, ?_, ?_⟩
      · change 0 ≤ s + (k : ℝ) * ℓ
        exact add_nonneg hstart (mul_nonneg (Nat.cast_nonneg _) hℓ)
      · exact (min_le_right _ _).trans hstop
      · change min (s + ((k : ℝ) + 1) * ℓ) (endOf (outerLen E.T N) te jo) -
          (s + (k : ℝ) * ℓ) ≤ scHm N
        calc
          _ ≤ s + ((k : ℝ) + 1) * ℓ - (s + (k : ℝ) * ℓ) :=
            sub_le_sub_right (min_le_left _ _) _
          _ = ℓ := by ring
          _ ≤ _ := hℓm

end ChaosF.Proofs
