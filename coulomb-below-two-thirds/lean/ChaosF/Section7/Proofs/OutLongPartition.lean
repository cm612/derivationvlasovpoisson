module

public import ChaosF.Section7.Proofs.OutAllowanceSum
public import ChaosF.Section4.Proofs.PartitionLengths

/-! # Partition of an outer step into nonempty auxiliary steps -/

@[expose] public section

namespace ChaosF.Proofs

open Set S7

/-- The auxiliary intervals tile the possibly shortened outer step, with
total nominal length at most four times the outer length scale. -/
theorem out_long_partition (T : ℝ) (hT : 0 < T) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, 2 ≤ N →
      ∀ (R : Run N) (E : Env) (Z : ℝ → Config N) (te : ℝ) (jo : ℕ),
        E.T = T → jo < nSteps (outerLen T N) te →
        let I := outStep R E Z te ∅ jo
        let A := auxStep R E Z te ∅ jo
        ∃ n : ℕ, 1 ≤ n ∧ (n : ℝ) * scHm N ≤ 4 * I.h ∧
          (A 0).a = I.a ∧ (A (n - 1)).b = I.b ∧
          (∀ k < n - 1, (A k).b = (A (k + 1)).a) ∧
          ∀ k < n, (A k).a < (A k).b := by
  obtain ⟨N₀, hpart⟩ := partition_lengths_proof T hT
  refine ⟨N₀, ?_⟩
  intro N hN hN2 R E Z te jo hET hjo I A
  obtain ⟨_, _, _, _, houter, hinner, _, _, _⟩ := hpart N hN
  rw [← hET] at houter hinner hjo
  obtain ⟨_, hsmall, hlarge⟩ := out_allowance_scales hN2
  have ho : 0 < outerLen E.T N :=
    (half_pos (powScale_pos _ (by omega))).trans_le houter.1
  have hi : 0 < innerLen E.T N :=
    (half_pos (powScale_pos _ (by omega))).trans_le hinner.1
  obtain ⟨hnum, hℓbound⟩ := floor_partition (scHm N) (innerLen E.T N) hi (hinner.2.trans hsmall)
  let ℓ := (nAux E.T N : ℝ) * innerLen E.T N
  have hℓ : 0 < ℓ := mul_pos (Nat.cast_pos.mpr (by unfold nAux; omega)) hi
  have ha (k : ℕ) : (A k).a = I.a + (k : ℝ) * ℓ := rfl
  have hb (k : ℕ) : (A k).b = min (I.a + ((k : ℝ) + 1) * ℓ) I.b := rfl
  have hte : I.a < te := (lt_div_iff₀ ho).mp (Nat.lt_ceil.mp hjo)
  have hspan : I.a < I.b := by
    change (jo : ℝ) * outerLen E.T N < min (((jo : ℝ) + 1) * outerLen E.T N) te
    refine lt_min ?_ (show (jo : ℝ) * outerLen E.T N < te from hte)
    rw [add_mul, one_mul]
    exact lt_add_of_pos_right _ ho
  have hspan' : I.b - I.a ≤ I.h := by
    calc
      _ ≤ ((jo : ℝ) + 1) * outerLen E.T N - (jo : ℝ) * outerLen E.T N :=
        sub_le_sub_right (min_le_left _ _) _
      _ = outerLen E.T N := by ring
      _ ≤ _ := houter.2
  let n := ⌈(I.b - I.a) / ℓ⌉₊
  have hn : 1 ≤ n := Nat.lt_ceil.mpr (by simpa using div_pos (sub_pos.mpr hspan) hℓ)
  have hlast : I.b ≤ I.a + (n : ℝ) * ℓ := by
    have hmul := (div_le_iff₀ hℓ).mp (Nat.le_ceil ((I.b - I.a) / ℓ))
    linarith only [hmul]
  have hbefore (k : ℕ) (hk : k < n) : I.a + (k : ℝ) * ℓ < I.b := by
    have hm := (lt_div_iff₀ hℓ).mp (Nat.lt_ceil.mp hk)
    linarith only [hm]
  have hcount : (n : ℝ) * scHm N ≤ 4 * I.h := by
    have hc := mul_lt_mul_of_pos_right
      (Nat.ceil_lt_add_one (div_nonneg (sub_nonneg.mpr hspan.le) hℓ.le)) hℓ
    rw [add_mul, div_mul_cancel₀ _ hℓ.ne', one_mul] at hc
    have hℓlo : scHm N ≤ 2 * ℓ := by
      have h := hℓbound.1
      change scHm N / 2 ≤ ℓ at h
      linarith
    have hℓhi : ℓ ≤ I.h := hℓbound.2.trans hlarge
    calc
      _ ≤ (n : ℝ) * (2 * ℓ) := mul_le_mul_of_nonneg_left hℓlo (Nat.cast_nonneg n)
      _ = 2 * ((n : ℝ) * ℓ) := by ring
      _ ≤ 4 * I.h := by linarith
  have hlcast : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
    exact_mod_cast (show n - 1 + 1 = n by omega)
  refine ⟨n, hn, hcount, by simp only [ha, Nat.cast_zero, zero_mul, add_zero], ?_, ?_, ?_⟩
  · rw [hb, hlcast, min_eq_right hlast]
  · intro k hk
    have hkn : k + 1 < n := by omega
    have he : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by norm_cast
    have hk' := hbefore (k + 1) hkn
    rw [he] at hk'
    rw [hb, ha, he, min_eq_left hk'.le]
  · intro k hk
    rw [ha, hb]
    apply lt_min _ (hbefore k hk)
    rw [add_mul, one_mul]
    linarith

end ChaosF.Proofs
