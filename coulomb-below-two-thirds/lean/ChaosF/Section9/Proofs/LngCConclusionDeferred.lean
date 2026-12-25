module

public import ChaosF.Section9.Proofs.LngCConclusionLow
public import ChaosF.Section9.Proofs.LngCConclusionSum
public import ChaosF.Section9.Proofs.LngCConclusionGain
public import ChaosF.Section9.Proofs.LngBStops

/-! # The gain for the deferred impulse on the long block -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block Entries sc eH live)
open S9 Set Classical

theorem lngC_conc_deferred (r : RunConst) (hr : r.Pos) (δ C : ℝ) (hδ : 0 < δ) (hC : 0 < C) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, 2 ≤ N →
      ∀ (T pad Cf cf : ℝ) (P : Pm) (E : Env) (R : Run N) (Z : ℝ → Config N)
        (te : ℝ) (g : ℕ) (D : Block N),
        Over pad Cf cf r E R Z te g D → Ready P D T pad Cf cf E.f →
        scBigH N / 2 ≤ blockLen E.T N → ∀ H : Entries N, IsHistory D H → ∀ t ∈ Icc 0 D.tf,
        (∀ D' ∈ Icc (sc (eH - δ) N) (sc xD N),
          ((live D.O fun i => D' ≤ imp D H t i).card : ℝ) ≤ C * (D.k * (sc xD N / D'))) →
        deferred R E Z te D H t ≤ (N : ℝ) ^ (-c) * (D.k * sc xT N) := by
  obtain ⟨c, hc, N₀, hgain⟩ := lngC_conc_gain δ C r.CR hδ hC (zero_le_one.trans hr.1)
  refine ⟨c, hc, N₀, ?_⟩
  intro N hN₀ hN T pad Cf cf P E R Z te g D ho hR hlow H hh t ht hcount
  obtain ⟨U, hU, hcard⟩ := lngC_conc_low hN hr ho hR hlow
  let S := U \ D.O
  have hk : 0 ≤ D.k := (Real.rpow_nonneg (Nat.cast_nonneg _) _).trans hR.k_low
  have hS : (S.card : ℝ) * scBigH N ≤ 4 * r.CR * (D.k * sc xT N) :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card
      (Finset.sdiff_subset : S ⊆ U))) (Real.rpow_nonneg (Nat.cast_nonneg _) _)).trans hcard
  refine (lngC_conc_sum hN D hR.physical H hh R E Z te t ht U
    (fun u hu => hU u ⟨hu.1, hu.2.trans_le ht.2⟩)).trans ?_
  refine hgain N hN₀ hN S (imp D H t) D.k hk hS (fun i _ => ?_) ?_
  · have hentry := lngA_entry_nonneg D hR.physical.range.1 H hh.range i
    have hmin : min t (entry D H i) ∈ Icc 0 D.tf :=
      ⟨le_min ht.1 hentry, (min_le_left _ _).trans ht.2⟩
    have h := lngB_imp_le D hR.physical hN H hh hmin i (min_le_right _ _)
    unfold imp at h ⊢
    rwa [min_eq_left (min_le_right t (entry D H i))] at h
  · intro d hd
    refine (Nat.cast_le.mpr (Finset.card_le_card ?_)).trans (hcount d hd)
    intro i hi
    obtain ⟨hiS, hiX⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hiS).2, hiX⟩

end ChaosF.Proofs
