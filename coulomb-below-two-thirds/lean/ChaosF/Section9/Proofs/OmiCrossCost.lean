module

public import ChaosF.Section4.Proofs.PartitionLengths
public import ChaosF.Section3.Proofs.HistoryCont
public import ChaosF.Section3.Proofs.SparseCells

/-! # Part F, Section 9: the pre-entry crossing cost in one block (L11220–11234) -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block Entries sc eUm eU ehs)
open Set

theorem omi_cross_cost {N : ℕ} (hN : 2 ≤ N) {T pad : ℝ} {f : ℝ → Phase → ℝ}
    (D : Block N) (hD : D.Physical T pad f) (H : Entries N) (hh : H.IsHistory D)
    {C c : ℝ} (hC : 0 < C) {m : ℕ} (hr : H.RegularBounds D f C c m)
    (ht : D.tf ≤ scBigH N) (i : Fin N) :
    H.crossI D 0 (min D.tf (H.entry D i)) i ≤ C * logScale N ^ m * (charge N / D.ε) *
      (1 / sc eUm N + scBigH N / sc ehs N) := by
  let v := min D.tf (H.entry D i)
  have hvT : v ≤ D.tf := min_le_left _ _
  have hvE : v ≤ H.entry D i := min_le_right _ _
  have hv0 : 0 ≤ v := le_min hD.range.1 (entry_nonneg D hD.range.1 H hh.range i)
  have hc := (hr.cross i 0 ⟨le_rfl, hD.range.1⟩ v ⟨hv0, hvT⟩ hvE).1
  rw [sub_zero] at hc
  have hn1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hn : (0 : ℝ) < N := zero_lt_one.trans_le hn1
  have hUm : 0 < sc eUm N := Real.rpow_pos_of_pos hn _
  have hhs : 0 < sc ehs N := Real.rpow_pos_of_pos hn _
  have hbig : 0 ≤ scBigH N := Real.rpow_nonneg hn.le _
  have hstep : sc ehs N ≤ H.hi D v i := le_max_left _ _
  have hstep_pos : 0 < H.hi D v i := hhs.trans_le hstep
  have hspeed : sc eUm N ≤ sc (if D.kind i = .primary then eU else eUm) N := by
    by_cases hi : D.kind i = .primary
    · rw [if_pos hi]
      exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eUm, S3.lStar, S3.eP, eta])
    · rw [if_neg hi]
  have hrecip : 1 / sc (if D.kind i = .primary then eU else eUm) N ≤ 1 / sc eUm N :=
    div_le_div_of_nonneg_left (by norm_num) hUm hspeed
  have htime : v / H.hi D v i ≤ scBigH N / sc ehs N := calc
    _ ≤ scBigH N / H.hi D v i := div_le_div_of_nonneg_right (hvT.trans ht) hstep_pos.le
    _ ≤ _ := div_le_div_of_nonneg_left hbig hhs hstep
  have hε : 0 < D.ε := Real.rpow_pos_of_pos hn _
  have hL : 0 ≤ logScale N := zero_le_one.trans (st_logScale_one hN)
  have hq : 0 ≤ charge N := by unfold charge; positivity
  have hcoef : 0 ≤ C * logScale N ^ m * (charge N / D.ε) := by positivity
  exact hc.trans (mul_le_mul_of_nonneg_left (add_le_add hrecip htime) hcoef)

lemma omi_block_tf {T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 2 ≤ N) (te : ℝ) (l : ℕ) :
    endOf (blockLen T N) te l - startOf (blockLen T N) l ≤ scBigH N := by
  have hB : 0 < scBigH N := powScale_pos _ (show 0 < N by omega)
  let n := ⌈T / scBigH N⌉₊
  have hn : 1 ≤ n := Nat.one_le_ceil_iff.mpr (div_pos hT hB)
  have hnr : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hceil : T / scBigH N ≤ (n : ℝ) := Nat.le_ceil _
  have hlen : blockLen T N ≤ scBigH N := by
    change T / (n : ℝ) ≤ scBigH N
    exact (div_le_iff₀ hnr).2 (by simpa only [mul_comm] using (div_le_iff₀ hB).1 hceil)
  calc
    _ ≤ ((l : ℝ) + 1) * blockLen T N - (l : ℝ) * blockLen T N :=
      sub_le_sub_right (min_le_left _ _) _
    _ = blockLen T N := by ring
    _ ≤ _ := hlen

#print axioms omi_cross_cost
#print axioms omi_block_tf

end ChaosF.Proofs
