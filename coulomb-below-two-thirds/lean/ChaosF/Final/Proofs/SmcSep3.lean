module

public import ChaosF.Final.Proofs.SmcDefs

/-! # Part F, `smc_sep_compl`, step (3): the mesh of `[0,T]`.

A function which is `L`-Lipschitz on `[0,T]` and below `r` at some time `t` is below `2r` at a mesh point
`k (r/L)`, `k <= ⌊T/(r/L)⌋`, the mesh point lying in `[0,T]`. -/

@[expose] public section

namespace ChaosF

open MeasureTheory InformationTheory Set Filter

lemma smc_mesh (T r L : ℝ) (hT : 0 ≤ T) (hr : 0 < r) (hL : 0 < L) (d : ℝ → ℝ)
    (hd : ∀ u ∈ Icc 0 T, ∀ w ∈ Icc 0 T, |d u - d w| ≤ L * |u - w|) (t : ℝ) (ht : t ∈ Icc 0 T)
    (hdt : d t < r) :
    ∃ k : ℕ, k ≤ ⌊T / (r / L)⌋₊ ∧ (k : ℝ) * (r / L) ∈ Icc 0 T ∧ d ((k : ℝ) * (r / L)) < 2 * r := by
  have hδpos : 0 < r / L := div_pos hr hL
  have hLδ : L * (r / L) = r := by field_simp
  have ht0 : 0 ≤ t / (r / L) := div_nonneg ht.1 hδpos.le
  have hk_le : ((⌊t / (r / L)⌋₊ : ℕ) : ℝ) ≤ t / (r / L) := Nat.floor_le ht0
  have hk_lt : t / (r / L) < ((⌊t / (r / L)⌋₊ : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one _
  have hs_le : ((⌊t / (r / L)⌋₊ : ℕ) : ℝ) * (r / L) ≤ t := by
    have := mul_le_mul_of_nonneg_right hk_le hδpos.le
    rwa [div_mul_cancel₀ _ hδpos.ne'] at this
  have ht_s : t - ((⌊t / (r / L)⌋₊ : ℕ) : ℝ) * (r / L) < r / L := by
    have := mul_lt_mul_of_pos_right hk_lt hδpos
    rw [add_mul, one_mul, div_mul_cancel₀ _ hδpos.ne'] at this
    linarith
  have hs0 : 0 ≤ ((⌊t / (r / L)⌋₊ : ℕ) : ℝ) * (r / L) := mul_nonneg (Nat.cast_nonneg _) hδpos.le
  have hsT : ((⌊t / (r / L)⌋₊ : ℕ) : ℝ) * (r / L) ∈ Icc 0 T := ⟨hs0, hs_le.trans ht.2⟩
  refine ⟨⌊t / (r / L)⌋₊, ?_, hsT, ?_⟩
  · exact Nat.floor_le_floor (div_le_div_of_nonneg_right ht.2 hδpos.le)
  · have hdist := hd _ hsT t ht
    have habs : |((⌊t / (r / L)⌋₊ : ℕ) : ℝ) * (r / L) - t| < r / L := by
      rw [abs_sub_lt_iff]
      constructor <;> linarith [ht_s, hs_le]
    have hL2 : L * |((⌊t / (r / L)⌋₊ : ℕ) : ℝ) * (r / L) - t| ≤ r := by
      calc L * |((⌊t / (r / L)⌋₊ : ℕ) : ℝ) * (r / L) - t| ≤ L * (r / L) :=
            mul_le_mul_of_nonneg_left habs.le hL.le
        _ = r := hLδ
    have := le_abs_self (d (((⌊t / (r / L)⌋₊ : ℕ) : ℝ) * (r / L)) - d t)
    linarith

end ChaosF
