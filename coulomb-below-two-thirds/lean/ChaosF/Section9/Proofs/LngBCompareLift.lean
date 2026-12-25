module

public import ChaosF.Section9.Proofs.LngBCompareBlocks
public import ChaosF.Section9.Proofs.LngAReadyLen
public import ChaosF.Section9.Proofs.LngBExtFloor

/-! # Lifting old-block integral bounds to the aligned long interval -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block sc)
open S9 Set MeasureTheory

lemma lngB_compare_block_subset (d te : ℝ) (m g l : ℕ) (hd : 0 ≤ d)
    (hm : 0 < m) (hl : l / m = g) :
    startOf (m * d) g ≤ startOf d l ∧ endOf d te l ≤ endOf (m * d) te g := by
  obtain ⟨ha, hb⟩ := (Nat.div_eq_iff hm).mp hl
  have ha' : (g : ℝ) * m ≤ l := by exact_mod_cast ha
  have hb' : (l : ℝ) + 1 ≤ ((g : ℝ) + 1) * m := by
    exact_mod_cast (show l + 1 ≤ (g + 1) * m by
      rw [Nat.add_mul, one_mul]
      have : 0 < g * m + m := Nat.add_pos_right _ hm
      omega)
  constructor
  · unfold startOf
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ha' hd
  · unfold endOf
    rw [← mul_assoc]
    exact min_le_min_right te (mul_le_mul_of_nonneg_right hb' hd)

lemma lngB_compare_block_card (n m g : ℕ) (hm : 0 < m) :
    ((Finset.range n).filter (fun l => l / m = g)).card ≤ m := by
  rw [lngB_compare_block_range _ _ _ hm, Nat.card_Ico]
  calc
    min ((g + 1) * m) n - g * m ≤ (g + 1) * m - g * m :=
      Nat.sub_le_sub_right (min_le_left _ _) _
    _ = m := by rw [Nat.add_mul, one_mul, Nat.add_sub_cancel_left]

theorem lngB_compare_lift {N : ℕ} (hN : 2 ≤ N) {pad Cf cf : ℝ} {r : RunConst} {E : Env}
    {R : Run N} {Z : ℝ → Config N} {te : ℝ} {g : ℕ} {D : Block N}
    (ho : Over pad Cf cf r E R Z te g D) (hlow : scBigH N / 2 ≤ blockLen E.T N)
    (F : ℕ → ℝ → ℝ) (hF : ∀ l, ContinuousOn (F l) (Icc 0 te))
    (K : ℝ) (hK : 0 ≤ K)
    (hb : ∀ l < nSteps (blockLen E.T N) te, l / longN E.T N = g →
      D.t₀ ≤ startOf (blockLen E.T N) l → endOf (blockLen E.T N) te l ≤ D.t₀ + D.tf →
      (∫ u in startOf (blockLen E.T N) l..endOf (blockLen E.T N) te l, F l u) ≤ K * scBigH N) :
    let G := fun u => F ⌊(D.t₀ + u) / blockLen E.T N⌋₊ (D.t₀ + u)
    IntervalIntegrable G volume 0 D.tf ∧ (∫ u in (0 : ℝ)..D.tf, G u) ≤ 4 * K * sc xT N := by
  intro G
  let d := blockLen E.T N
  let m := longN E.T N
  let a := startOf (longLen E.T N) g
  let b := endOf (longLen E.T N) te g
  let W := fun u => F ⌊u / d⌋₊ u
  let I := (Finset.range (nSteps d te)).filter (fun l => l / m = g)
  obtain ⟨hd, _, _, hlong⟩ := lngA_ready_len ho.good.data.T_pos hN
  have hm : 0 < m := Nat.one_le_ceil_iff.mpr (div_pos (powScale_pos _ (by omega)) hd)
  obtain ⟨ha, hab, hbte, _⟩ := lngA_ready_times ho.good.data.T_pos hN ho.te_mem ho.idx
  have ht₀ : D.t₀ = a := congrArg Block.t₀ ho.eq
  have htf : D.tf = b - a := congrArg Block.tf ho.eq
  have hsum : (∑ l ∈ I, ∫ u in startOf d l..endOf d te l, F l u) = ∫ u in a..b, W u :=
    lngB_compare_blocks d te m g hd hm ho.te_mem.1 ho.idx F hF
  have hW : IntervalIntegrable W volume 0 te := by
    refine lngB_ext_floor_integrable d te hd ho.te_mem.1 F fun l hl => ?_
    have hstart : startOf d l ≤ te := (lt_div_iff₀ hd).mp (Nat.lt_ceil.mp hl) |>.le
    refine ((hF l).mono (Icc_subset_Icc (mul_nonneg (Nat.cast_nonneg l) hd.le)
      (min_le_right _ _))).intervalIntegrable_of_Icc ?_
    exact le_min (mul_le_mul_of_nonneg_right (by linarith : (l : ℝ) ≤ l + 1) hd.le) hstart
  constructor
  · change IntervalIntegrable (fun u => W (D.t₀ + u)) volume 0 D.tf
    rw [ht₀, htf]
    have hsub : IntervalIntegrable W volume a b := hW.mono_set (by
      rw [uIcc_of_le hab, uIcc_of_le ho.te_mem.1]
      exact Icc_subset_Icc ha.1 hbte)
    have htrans := hsub.comp_add_left a
    change IntervalIntegrable (fun u => W (a + u)) volume (a - a) (b - a) at htrans
    simpa only [sub_self] using htrans
  · change (∫ u in (0 : ℝ)..D.tf, W (D.t₀ + u)) ≤ _
    rw [ht₀, htf, intervalIntegral.integral_comp_add_left, add_zero, show a + (b - a) = b by ring, ← hsum]
    have hterm (l : ℕ) (hl : l ∈ I) :
        (∫ u in startOf d l..endOf d te l, F l u) ≤ K * scBigH N := by
      obtain ⟨hl, hg⟩ := Finset.mem_filter.mp hl
      obtain ⟨hla, hlb⟩ := lngB_compare_block_subset d te m g l hd.le hm hg
      refine hb l (Finset.mem_range.mp hl) hg (ht₀.trans_le hla) ?_
      rw [ht₀, htf, show a + (b - a) = b by ring]
      exact hlb
    have hcard : (I.card : ℝ) ≤ m := by exact_mod_cast lngB_compare_block_card (nSteps d te) m g hm
    have hscale : 0 ≤ scBigH N := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hlen : (m : ℝ) * scBigH N ≤ 4 * sc xT N := by
      have hd' : scBigH N ≤ 2 * d := by change scBigH N / 2 ≤ d at hlow; linarith
      calc
        _ ≤ (m : ℝ) * (2 * d) := mul_le_mul_of_nonneg_left hd' (Nat.cast_nonneg m)
        _ = 2 * longLen E.T N := by change _ = 2 * ((m : ℝ) * d); ring
        _ ≤ _ := by linarith
    calc
      _ ≤ ∑ _l ∈ I, K * scBigH N := Finset.sum_le_sum hterm
      _ = (I.card : ℝ) * (K * scBigH N) := by simp
      _ ≤ (m : ℝ) * (K * scBigH N) := mul_le_mul_of_nonneg_right hcard (mul_nonneg hK hscale)
      _ = K * ((m : ℝ) * scBigH N) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hlen hK).trans_eq (by ring)

end ChaosF.Proofs
