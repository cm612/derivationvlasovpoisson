module

public import ChaosF.Section9.LongDefs

/-! # A fixed grid of lower approximations to the target exponent -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (sc)
open S9 Set Classical

theorem lngC_target_bins (κ : ℝ) (hκ : 0 < κ) :
    ∃ B : Finset ℝ, (∀ b ∈ B, b ∈ Icc xe xD) ∧
      ∀ x ∈ Icc xe xD, ∃ b ∈ B, b ≤ x ∧ x ≤ b + κ := by
  let grid (i : ℕ) : ℝ := xe + (i : ℝ) * κ
  let z := (xD - xe) / κ
  have hz : 0 ≤ z := by
    exact div_nonneg (sub_nonneg.mpr (by norm_num [xD, xe, eta])) hκ.le
  refine ⟨(Finset.range (⌊z⌋₊ + 1)).image grid, ?_, ?_⟩
  · intro b hb
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hb
    have hi' : i ≤ ⌊z⌋₊ := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    have hir : (i : ℝ) ≤ z :=
      (show (i : ℝ) ≤ (⌊z⌋₊ : ℕ) by exact_mod_cast hi').trans (Nat.floor_le hz)
    refine ⟨le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg i) hκ.le), ?_⟩
    have hle := (le_div_iff₀ hκ).mp hir
    dsimp only [grid]
    linarith only [hle]
  · intro x hx
    let y := (x - xe) / κ
    have hy : 0 ≤ y := div_nonneg (sub_nonneg.mpr hx.1) hκ.le
    have hyz : y ≤ z := div_le_div_of_nonneg_right (sub_le_sub_right hx.2 _) hκ.le
    let i := ⌊y⌋₊
    have hi := Nat.floor_mono hyz
    refine ⟨grid i, Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (Nat.lt_succ_of_le hi), rfl⟩,
      ?_, ?_⟩
    · have hlo : (i : ℝ) * κ ≤ x - xe := (le_div_iff₀ hκ).mp (Nat.floor_le hy)
      dsimp only [grid]
      linarith only [hlo]
    · have hhi : x - xe < ((i : ℝ) + 1) * κ :=
        (div_lt_iff₀ hκ).mp (Nat.lt_floor_add_one y)
      dsimp only [grid]
      linarith only [hhi]

lemma lngC_target_bin_sep {N : ℕ} (hN : 2 ≤ N) {P : Pm} {b x : ℝ}
    (hb : b ≤ x) (hx : x ≤ b + P.κ) :
    sc (xT+b-xD) N ≤ sc (xT+x-xD) N ∧
      sc (-2*P.κ) N * sc (xT+x-xD) N ≤ sc (-P.κ) N * sc (xT+b-xD) N := by
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  refine ⟨Real.rpow_le_rpow_of_exponent_le hn (by linarith only [hb]), ?_⟩
  unfold sc
  rw [← Real.rpow_add (zero_lt_one.trans_le hn), ← Real.rpow_add (zero_lt_one.trans_le hn)]
  exact Real.rpow_le_rpow_of_exponent_le hn (by linarith only [hx])

end ChaosF.Proofs
