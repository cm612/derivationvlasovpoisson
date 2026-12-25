module

public import ChaosF.Section9.Proofs.LngBCompareLift

/-! # The union of the old omitted sets on the long block -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block sc)
open S9 Set

theorem lngC_conc_low {N : ℕ} (hN : 2 ≤ N) {T pad Cf cf : ℝ} {P : Pm} {r : RunConst}
    (hr : r.Pos) {E : Env} {R : Run N} {Z : ℝ → Config N} {te : ℝ} {g : ℕ} {D : Block N}
    (ho : Over pad Cf cf r E R Z te g D) (hR : Ready P D T pad Cf cf E.f)
    (hlow : scBigH N / 2 ≤ blockLen E.T N) :
    ∃ U : Finset (Fin N), (∀ u ∈ Ioo 0 D.tf, oldU R E Z te D u ⊆ U) ∧
      (U.card : ℝ) * scBigH N ≤ 4 * r.CR * (D.k * sc xT N) := by
  let d := blockLen E.T N
  let m := longN E.T N
  let I := (Finset.range (nSteps d te)).filter (fun l => l / m = g)
  let U := I.biUnion (R.U E Z te)
  obtain ⟨hd, _, _, hlong⟩ := lngA_ready_len ho.good.data.T_pos hN
  have hm : 0 < m := Nat.one_le_ceil_iff.mpr (div_pos (powScale_pos _ (by omega)) hd)
  have hstart : D.t₀ = startOf (longLen E.T N) g := congrArg Block.t₀ ho.eq
  have hend : D.t₀ + D.tf = endOf (longLen E.T N) te g := by
    rw [ho.eq]
    change startOf (longLen E.T N) g + (endOf (longLen E.T N) te g - startOf (longLen E.T N) g) = _
    ring
  have hindex (u : ℝ) (hu : u ∈ Ioo 0 D.tf) : ⌊(D.t₀ + u) / d⌋₊ ∈ I := by
    let v := (D.t₀ + u) / d
    have hva : ((g * m : ℕ) : ℝ) ≤ v := by
      apply (le_div_iff₀ hd).mpr
      rw [hstart]
      unfold startOf longLen
      push_cast
      linarith only [hu.1, show (g : ℝ) * m * d = (g : ℝ) * ((m : ℝ) * d) from mul_assoc _ _ _]
    have hvb : v < (((g + 1) * m : ℕ) : ℝ) := by
      apply (div_lt_iff₀ hd).mpr
      have hv : D.t₀ + u < endOf (longLen E.T N) te g := by rw [← hend]; linarith [hu.2]
      refine hv.trans_le ?_
      unfold endOf
      convert (min_le_left (((g : ℝ) + 1) * longLen E.T N) te) using 1
      unfold longLen
      push_cast
      ring
    have hvte : v < te / d :=
      (div_lt_div_iff_of_pos_right hd).mpr (calc
        D.t₀ + u < D.t₀ + D.tf := by linarith [hu.2]
        _ ≤ te := hend.trans_le (min_le_right _ _))
    have hv0 : 0 ≤ v := (Nat.cast_nonneg _).trans hva
    have hfloor := Nat.floor_le hv0
    have hleft : g * m ≤ ⌊v⌋₊ := Nat.le_floor hva
    have hright : ⌊v⌋₊ < (g + 1) * m := by exact_mod_cast hfloor.trans_lt hvb
    have hn : ⌊v⌋₊ < nSteps d te := Nat.lt_ceil.mpr (hfloor.trans_lt hvte)
    change ⌊v⌋₊ ∈ (Finset.range (nSteps d te)).filter (fun l => l / m = g)
    rw [lngB_compare_block_range _ _ _ hm]
    exact Finset.mem_Ico.mpr ⟨hleft, lt_min hright hn⟩
  refine ⟨U, ?_, ?_⟩
  · intro u hu i hi
    exact Finset.mem_biUnion.mpr ⟨_, hindex u hu, hi⟩
  have hCR : 0 ≤ r.CR := zero_le_one.trans hr.1
  have hk : 0 ≤ D.k := (Real.rpow_nonneg (Nat.cast_nonneg _) _).trans hR.k_low
  have hcard : (U.card : ℝ) ≤ (m : ℝ) * (r.CR * D.k) := by
    calc
      _ ≤ ∑ l ∈ I, ((R.U E Z te l).card : ℝ) := by
        exact_mod_cast (Finset.card_biUnion_le (s := I) (t := R.U E Z te))
      _ ≤ ∑ _l ∈ I, r.CR * D.k := by
        refine Finset.sum_le_sum fun l hl => ?_
        have hl' := Finset.mem_range.mp (Finset.mem_filter.mp hl).1
        obtain ⟨hReady, _, hcardU, _, _⟩ := ho.valid l hl'
        exact (hcardU.trans hReady.k_up).trans (mul_le_mul_of_nonneg_left hR.k_low hCR)
      _ = (I.card : ℝ) * (r.CR * D.k) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (lngB_compare_block_card _ _ _ hm)) (mul_nonneg hCR hk)
  have hH : 0 ≤ scBigH N := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hd' : scBigH N ≤ 2 * d := by change scBigH N / 2 ≤ d at hlow; linarith
  have hlen : (m : ℝ) * scBigH N ≤ 4 * sc xT N := calc
    _ ≤ (m : ℝ) * (2 * d) := mul_le_mul_of_nonneg_left hd' (Nat.cast_nonneg _)
    _ = 2 * longLen E.T N := by change _ = 2 * ((m : ℝ) * d); ring
    _ ≤ _ := by linarith
  calc
    _ ≤ ((m : ℝ) * (r.CR * D.k)) * scBigH N := mul_le_mul_of_nonneg_right hcard hH
    _ = (r.CR * D.k) * ((m : ℝ) * scBigH N) := by ring
    _ ≤ (r.CR * D.k) * (4 * sc xT N) := mul_le_mul_of_nonneg_left hlen (mul_nonneg hCR hk)
    _ = _ := by ring

end ChaosF.Proofs
