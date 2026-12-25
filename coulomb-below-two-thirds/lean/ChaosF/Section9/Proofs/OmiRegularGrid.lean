module

public import ChaosF.Section4.Proofs.PartitionLengths

/-! # The old block containing each inner step -/

@[expose] public section

namespace ChaosF.Proofs

open Set

theorem omi_regular_grid (T : ℝ) (hT : 0 < T) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, 2 ≤ N → ∀ (E : Env), E.T = T →
      ∀ (R : Run N) (Z : ℝ → Config N) (te : ℝ) (j : ℕ),
      j < nSteps (innerLen T N) te →
      let I := R.inner E Z te j
      let l := j / (nOuter T N * nInner T N)
      let D := R.block E Z te l
      l < nSteps (blockLen T N) te ∧ I.J = R.U E Z te l ∧
        D.t₀ ≤ I.a ∧ I.a ≤ I.b ∧ I.b ≤ D.t₀ + D.tf ∧ I.b-I.a ≤ scH N := by
  obtain ⟨N₀, hparts⟩ := partition_lengths_proof T hT
  refine ⟨N₀, ?_⟩
  intro N hN₀ hN E hET R Z te j hj
  let k := nOuter T N * nInner T N
  let l := j / k
  let L := innerLen T N
  let H := blockLen T N
  obtain ⟨hO, hI, _, hHrange, _, hLrange, _, hHO, hOL⟩ := hparts N hN₀
  have hk : 0 < k := Nat.mul_pos (by omega) (by omega)
  have hL : 0 < L := (half_pos (powScale_pos _ (by omega : 0 < N))).trans_le hLrange.1
  have hH : 0 < H := (half_pos (powScale_pos _ (by omega : 0 < N))).trans_le hHrange.1
  have hHL : H = (k : ℝ) * L := by
    change blockLen T N = _ * innerLen T N
    rw [hHO, hOL]
    simp only [k, Nat.cast_mul, mul_assoc]
  have hj₀ : l*k ≤ j := Nat.div_mul_le_self _ _
  have hj₁ : j < (l+1)*k := (Nat.div_lt_iff_lt_mul hk).mp (Nat.lt_succ_self l)
  have hj₂ : j+1 ≤ (l+1)*k := hj₁
  have hs : startOf H l ≤ startOf L j := by
    unfold startOf
    rw [hHL, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hj₀) hL.le
  have ht : startOf L j < ((l : ℝ)+1)*H := by
    unfold startOf
    rw [hHL, ← mul_assoc]
    exact mul_lt_mul_of_pos_right (by exact_mod_cast hj₁) hL
  have hend : ((j : ℝ)+1)*L ≤ ((l : ℝ)+1)*H := by
    rw [hHL, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hj₂) hL.le
  have hjtime : startOf L j < te := (lt_div_iff₀ hL).mp (Nat.lt_ceil.mp hj)
  have hl : l < nSteps H te := Nat.lt_ceil.mpr ((lt_div_iff₀ hH).mpr (hs.trans_lt hjtime))
  have hfloor : ⌊startOf L j / H⌋₊ = l := by
    have h₁ : (l : ℝ) ≤ startOf L j / H := (le_div_iff₀ hH).mpr hs
    have h₂ : startOf L j / H < (l : ℝ)+1 := (div_lt_iff₀ hH).mpr ht
    exact (Nat.floor_eq_iff (div_nonneg (mul_nonneg (Nat.cast_nonneg j) hL.le) hH.le)).mpr ⟨h₁, h₂⟩
  have hstep : startOf L j ≤ endOf L te j := by
    exact le_min (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hL.le) hjtime.le
  have he : endOf L te j ≤ endOf H te l := min_le_min hend le_rfl
  have hwidth : endOf L te j - startOf L j ≤ scH N := by
    calc
      _ ≤ ((j : ℝ)+1)*L - (j : ℝ)*L := sub_le_sub_right (min_le_left _ _) _
      _ = L := by ring
      _ ≤ _ := hLrange.2
  dsimp only
  refine ⟨hl, ?_, ?_, ?_, ?_, ?_⟩
  · change R.U E Z te ⌊startOf (innerLen E.T N) j / blockLen E.T N⌋₊ = R.U E Z te l
    rw [hET, hfloor]
  · change startOf (blockLen E.T N) l ≤ startOf (innerLen E.T N) j
    simpa only [hET] using hs
  · change startOf (innerLen E.T N) j ≤ endOf (innerLen E.T N) te j
    simpa only [hET] using hstep
  · change endOf (innerLen E.T N) te j ≤ startOf (blockLen E.T N) l +
        (endOf (blockLen E.T N) te l - startOf (blockLen E.T N) l)
    rw [hET]
    linarith only [he]
  · change endOf (innerLen E.T N) te j - startOf (innerLen E.T N) j ≤ scH N
    simpa only [hET] using hwidth

end ChaosF.Proofs
