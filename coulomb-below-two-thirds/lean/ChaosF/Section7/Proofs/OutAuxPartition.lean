module

public import ChaosF.Section7.Proofs.OutLongPartition

/-! Partition of a nonempty auxiliary step into consecutive inner steps. -/

@[expose] public section

namespace ChaosF.Proofs

open Set S7

theorem out_aux_partition (T : ℝ) (hT : 0 < T) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, 2 ≤ N → ∀ (R : Run N) (E : Env) (Z : ℝ → Config N)
      (te : ℝ) (jo k : ℕ), E.T = T → jo < nSteps (outerLen T N) te →
      let I := auxStep R E Z te ∅ jo k
      I.a < I.b → ∃ n : ℕ,
        let j := fun e : ℕ => jo * nInner T N + k * nAux T N + e
        let A := fun e => R.inner E Z te (j e)
        1 ≤ n ∧ (n : ℝ) * scH N ≤ 4 * I.h ∧ (A 0).a = I.a ∧ (A (n - 1)).b = I.b ∧
          (∀ e < n - 1, (A e).b = (A (e + 1)).a) ∧
          ∀ e < n, j e < nSteps (innerLen T N) te ∧ j e / nInner T N = jo ∧
            (j e % nInner T N) / nAux T N = k := by
  obtain ⟨N₀, hpart⟩ := partition_lengths_proof T hT
  refine ⟨N₀, ?_⟩
  intro N hN₀ hN R E Z te jo k hET _ I hab
  obtain ⟨_, hm, _, _, _, hl, _, _, ho⟩ := hpart N hN₀
  obtain ⟨_, hHm, _⟩ := out_allowance_scales hN
  let ℓ := innerLen T N
  let m := nInner T N
  let p := nAux T N
  let q := jo * m + k * p
  let j (e : ℕ) := q + e
  let A (e : ℕ) := R.inner E Z te (j e)
  have hH : 0 < scH N := powScale_pos _ (by omega)
  have hℓ : 0 < ℓ := (half_pos hH).trans_le hl.1
  obtain ⟨hp, hpℓ⟩ := floor_partition (scHm N) ℓ hℓ (hl.2.trans hHm)
  have hA (e : ℕ) : (A e).a = (j e : ℝ) * ℓ := by
    simp only [A, Run.inner, Run.bare, startOf, hET, ℓ]
  have hB (e : ℕ) : (A e).b = min (((j e : ℝ) + 1) * ℓ) te := by
    simp only [A, Run.inner, Run.bare, endOf, hET, ℓ]
  have ha : I.a = (q : ℝ) * ℓ := by
    simp only [I, auxStep, startOf, hET, ho, q, m, p, ℓ, Nat.cast_add, Nat.cast_mul]
    ring
  have hb : I.b = min (((q : ℝ) + p) * ℓ) (min (((jo : ℝ) + 1) * m * ℓ) te) := by
    simp only [I, auxStep, startOf, endOf, hET, ho, q, m, p, ℓ, Nat.cast_add, Nat.cast_mul]
    congr 2 <;> ring
  let n := ⌈(I.b - I.a) / ℓ⌉₊
  have hn : 1 ≤ n := Nat.lt_ceil.mpr (by simpa using div_pos (sub_pos.mpr hab) hℓ)
  have hlast : I.b ≤ (j n : ℝ) * ℓ := by
    have h : I.b - I.a ≤ (n : ℝ) * ℓ :=
      (div_le_iff₀ hℓ).mp (Nat.le_ceil ((I.b - I.a) / ℓ))
    rw [ha] at h
    simp only [j, Nat.cast_add, add_mul]
    linarith only [h]
  have hbefore (e : ℕ) (he : e < n) : (j e : ℝ) * ℓ < I.b := by
    have h := (lt_div_iff₀ hℓ).mp (Nat.lt_ceil.mp he)
    rw [ha] at h
    simp only [j, Nat.cast_add, add_mul]
    linarith only [h]
  have hbefore_p (e : ℕ) (he : e < n) : e < p := by
    have h := (hbefore e he).trans_le (hb ▸ min_le_left _ _)
    simp only [j, Nat.cast_add] at h
    exact_mod_cast (show (e : ℝ) < p from by
      linarith only [lt_of_mul_lt_mul_right h hℓ.le])
  have houter (e : ℕ) (he : e < n) : j e < (jo + 1) * m := by
    have h := (hbefore e he).trans_le (hb ▸ (min_le_right _ _).trans (min_le_left _ _))
    have h' := lt_of_mul_lt_mul_right h hℓ.le
    exact_mod_cast h'
  have hnp : n ≤ p := by
    have h := hbefore_p (n - 1) (by omega)
    omega
  have hn_grid : j n ≤ (jo + 1) * m := by
    have h := houter (n - 1) (by omega)
    dsimp [j] at h ⊢
    omega
  have hcount : (n : ℝ) * scH N ≤ 4 * I.h := by
    have hc : (n : ℝ) ≤ p := by exact_mod_cast hnp
    have hh : scH N ≤ 2 * ℓ := by linarith only [hl.1]
    have hℓcap : (p : ℝ) * ℓ ≤ scHm N := hpℓ.2
    change _ ≤ 4 * scHm N
    calc
      _ ≤ (p : ℝ) * (2 * ℓ) := mul_le_mul hc hh hH.le (Nat.cast_nonneg _)
      _ = 2 * ((p : ℝ) * ℓ) := by ring
      _ ≤ 4 * scHm N := by linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) p) hℓ.le]
  refine ⟨n, hn, hcount, ?_, ?_, ?_, ?_⟩
  · change (A 0).a = I.a
    simp only [hA, ha, j, add_zero]
  · change (A (n - 1)).b = I.b
    have hlc : (j (n - 1) : ℝ) + 1 = (j n : ℝ) := by
      exact_mod_cast (show j (n - 1) + 1 = j n by dsimp [j]; omega)
    rw [hB, hlc]
    apply le_antisymm
    · rw [hb]
      have hc₁ : (j n : ℝ) ≤ (q : ℝ) + p := by exact_mod_cast Nat.add_le_add_left hnp q
      have hc₂ : (j n : ℝ) ≤ ((jo : ℝ) + 1) * m := by exact_mod_cast hn_grid
      exact le_min ((min_le_left _ _).trans (mul_le_mul_of_nonneg_right hc₁ hℓ.le))
        (le_min ((min_le_left _ _).trans (mul_le_mul_of_nonneg_right hc₂ hℓ.le)) (min_le_right _ _))
    · exact le_min hlast (hb ▸ (min_le_right _ _).trans (min_le_right _ _))
  · intro e he
    change (A e).b = (A (e + 1)).a
    have hj : (j (e + 1) : ℝ) = (j e : ℝ) + 1 := by simp [j, Nat.cast_add, add_assoc]
    have ht := (hbefore (e + 1) (by omega)).le.trans (hb ▸ (min_le_right _ _).trans (min_le_right _ _))
    rw [hB, hA, ← hj, min_eq_left ht]
  · intro e he
    have hjte := (hbefore e he).trans_le (hb ▸ (min_le_right _ _).trans (min_le_right _ _))
    have hrem : k * p + e < m := by
      have h := houter e he
      rw [Nat.add_mul, one_mul] at h
      dsimp [j, q] at h
      omega
    change j e < nSteps ℓ te ∧ j e / m = jo ∧ (j e % m) / p = k
    refine ⟨Nat.lt_ceil.mpr ((lt_div_iff₀ hℓ).mpr hjte), ?_, ?_⟩
    · change (jo * m + k * p + e) / m = jo
      rw [Nat.add_assoc, Nat.mul_comm jo m, Nat.mul_add_div (by omega : 0 < m),
        Nat.div_eq_of_lt hrem, add_zero]
    · change ((jo * m + k * p + e) % m) / p = k
      rw [Nat.add_assoc, Nat.add_comm (jo * m), Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt hrem, Nat.mul_comm k p, Nat.mul_add_div (by omega : 0 < p),
        Nat.div_eq_of_lt (hbefore_p e he), add_zero]

end ChaosF.Proofs
