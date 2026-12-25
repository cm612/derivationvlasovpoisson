module

public import ChaosF.Section9.Proofs.LngAReadyLen

/-! A deterministic polynomial catalogue of all aligned long-block and slab starts. -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (sc)
open S9 Set Classical

/-- Catalogue every possible slab start before the terminal time is chosen. -/
theorem lngC_ready_slabs (T : ℝ) (hT : 0 < T) (𝒵 : Finset ℝ) :
    ∃ mt N₀ : ℕ, ∀ N ≥ N₀, 2 ≤ N → ∃ 𝒯 : Finset ℝ,
      (𝒯.card : ℝ) ≤ (N : ℝ) ^ mt ∧ (∀ s ∈ 𝒯, s ∈ Icc 0 T) ∧
      ∀ te ∈ Icc 0 T, ∀ g < nSteps (longLen T N) te,
        startOf (longLen T N) g ∈ 𝒯 ∧ ∀ x ∈ 𝒵, ∀ l : ℕ,
          l * sc (xT - x) N ≤ endOf (longLen T N) te g - startOf (longLen T N) g →
            startOf (longLen T N) g + l * sc (xT - x) N ∈ 𝒯 := by
  let B := insert 0 𝒵
  have hB : B.Nonempty := ⟨0, Finset.mem_insert_self _ _⟩
  let e := B.sup' hB (fun x => x - xT)
  obtain ⟨M, hM⟩ := exists_nat_ge (max 1 e)
  have hMx (x : ℝ) (hx : x ∈ B) : x - xT ≤ (M : ℝ) :=
    (Finset.le_sup' (fun x => x - xT) hx).trans ((le_max_right _ _).trans hM)
  obtain ⟨nT, hnT⟩ := exists_nat_ge T
  refine ⟨(M + 2) + (1 + (M + 2)), max nT B.card, ?_⟩
  intro N hlarge hN
  have hTN : T ≤ (N : ℝ) := hnT.trans (by exact_mod_cast (show nT ≤ N by omega))
  have hRN : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hRNpos : (0 : ℝ) < N := zero_lt_one.trans_le hRN
  let J := Finset.range (N ^ (M + 1) + 1)
  let I := J ×ˢ (B ×ˢ J)
  let point (p : ℕ × ℝ × ℕ) := startOf (longLen T N) p.1 + p.2.2 * sc (xT - p.2.1) N
  let 𝒯 := (I.image point).filter (fun t => t ∈ Icc 0 T)
  have hindex {j : ℕ} {L : ℝ} (hL : sc (-(M : ℝ)) N ≤ L) (hj : (j : ℝ) * L ≤ T) : j ∈ J := by
    have h := (mul_le_mul_of_nonneg_left hL (Nat.cast_nonneg j)).trans (hj.trans hTN)
    unfold sc at h
    rw [Real.rpow_neg hRNpos.le, Real.rpow_natCast, ← div_eq_mul_inv] at h
    have hj' := (div_le_iff₀ (pow_pos hRNpos M)).mp h
    rw [← pow_succ' (N : ℝ) M] at hj'
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (by exact_mod_cast hj'))
  have hpow (x : ℝ) (hx : x ∈ B) : sc (-(M : ℝ)) N ≤ sc (xT - x) N :=
    Real.rpow_le_rpow_of_exponent_le hRN (by linarith [hMx x hx])
  have hJ : J.card ≤ N ^ (M + 2) := by
    rw [show J.card = N ^ (M + 1) + 1 from Finset.card_range _, pow_succ' N (M + 1)]
    have h := Nat.mul_le_mul_right (N ^ (M + 1)) hN
    have hpos : 1 ≤ N ^ (M + 1) := one_le_pow₀ (show 1 ≤ N by omega)
    omega
  refine ⟨𝒯, ?_, fun s hs => (Finset.mem_filter.mp hs).2, ?_⟩
  · have hcard : 𝒯.card ≤ N ^ ((M + 2) + (1 + (M + 2))) := by
      calc
        𝒯.card ≤ I.card := (Finset.card_filter_le _ _).trans Finset.card_image_le
        _ = J.card * (B.card * J.card) := by dsimp [I]; simp only [Finset.card_product]
        _ ≤ N ^ (M + 2) * (N * N ^ (M + 2)) := Nat.mul_le_mul hJ (Nat.mul_le_mul (by omega) hJ)
        _ = _ := by rw [pow_add N (M + 2) (1 + (M + 2)), pow_add N 1 (M + 2), pow_one]
    exact_mod_cast hcard
  · intro te hte g hg
    obtain ⟨hstart, _, hend, _⟩ := lngA_ready_times hT hN hte hg
    have hzero : (0 : ℝ) ∈ B := Finset.mem_insert_self _ _
    have hlong := (lngA_ready_len hT hN).2.2.1
    have hgscale : sc (-(M : ℝ)) N ≤ sc xT N := by simpa only [sub_zero] using hpow 0 hzero
    have hgJ : g ∈ J := hindex (hgscale.trans hlong) hstart.2
    constructor
    · have h0J : 0 ∈ J := Finset.mem_range.mpr (Nat.zero_lt_succ _)
      refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(g, 0, 0), ?_, ?_⟩, hstart⟩
      · exact Finset.mem_product.mpr ⟨hgJ, Finset.mem_product.mpr ⟨hzero, h0J⟩⟩
      · simp [point]
    · intro x hx l hl
      have hxB : x ∈ B := Finset.mem_insert_of_mem hx
      have hlt : (l : ℝ) * sc (xT - x) N ≤ T := by linarith [hstart.1, hend, hte.2]
      have hlJ := hindex (hpow x hxB) hlt
      refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(g, x, l), ?_, rfl⟩, ?_⟩
      · exact Finset.mem_product.mpr ⟨hgJ, Finset.mem_product.mpr ⟨hxB, hlJ⟩⟩
      · have hxpos : 0 ≤ sc (xT - x) N := (Real.rpow_pos_of_pos hRNpos _).le
        exact ⟨add_nonneg hstart.1 (mul_nonneg (Nat.cast_nonneg _) hxpos), by linarith [hend, hte.2]⟩

end ChaosF.Proofs
