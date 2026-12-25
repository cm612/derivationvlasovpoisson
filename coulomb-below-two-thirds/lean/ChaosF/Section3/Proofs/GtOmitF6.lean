module

public import ChaosF.Section3.Proofs.GtOmitF4
public import ChaosF.Section3.Proofs.GtOmitF5b

/-! # The omitted tube fields for the medium classes (`GtOmitF6`)

For one configuration `Z` and one omitted set `O'`, with the four counting hypotheses (the
conclusions of the applications of `gg_omit_chain`, `gg_omit_pair`, `gg_omit_vel`):
* `gf_tracks_med`: the tubes of the direct medium labels (`κ = .medium`, `¬AddMedium`);
* `gf_tracks_mid`: the mixed tubes of all medium labels, width `10⁴ midWidth`;
* `gf_tracks_add`: the tubes of the additional medium labels, width `K max(sc(eB lStar), sc(eb)/U)`.
The counts are bounded by constants `bm`, `bp * bc`; the widths and exponents are hypotheses. -/

@[expose] public section

open MeasureTheory Set Finset Classical
open scoped ENNReal

namespace ChaosF.Proofs

open ChaosF S3 RepulsiveChaos

/-- The direct medium tubes (`κ = .medium`, not additional). -/
lemma gf_tracks_med {N : ℕ} (hN : 2 ≤ N) (φ : ℝ → ℝ → Phase → Phase) (t₀ : ℝ) (Z : Config N)
    (O' : Finset (Fin N)) (m₀ : ℕ) (C₀ : ℝ) (bm : ℕ) (hC : (10 : ℝ) ^ 13 ≤ C₀)
    (hO : ∀ i, i ∉ O' → (group φ t₀ Z i).card ≤ m₀)
    (hM : gf_ChainH φ t₀ Z O' m₀ (gt_RDm φ N t₀) C₀ (1 + eh0 + 2 * eB lStar) bm)
    (u₁ u₂ U : ℝ) (z : Phase) (hU : 0 < U) (hu₁ : 0 ≤ u₁) (hu₁₂ : u₁ ≤ u₂)
    (hu₂ : u₂ ≤ 3 * sc eH N) (hlen : (u₂ - u₁) * U ≤ sc eh0 N) (hz : ‖z.1‖ + ‖z.2‖ ≤ (N : ℝ) ^ 7)
    (hB0 : 0 < 10000 * tubeWidth N (sc (eB lStar) N) U)
    (hBU : 10000 * tubeWidth N (sc (eB lStar) N) U ≤ U)
    (hB8 : 1 / (N : ℝ) ^ 8 ≤ 10000 * tubeWidth N (sc (eB lStar) N) U) (hU5 : U ≤ (N : ℝ) ^ 5) :
    (tubeCount φ t₀ Z (live O' fun j => cls φ t₀ Z m₀ O' j = .medium ∧
        ¬ AddMedium φ t₀ Z m₀ O' j) (Icc u₁ u₂) (10000 * tubeWidth N (sc (eB lStar) N) U) U z).card
      ≤ bm := by
  have hN1 : 1 ≤ N := by omega
  set B := 10000 * tubeWidth N (sc (eB lStar) N) U with hBdef
  have hsub1 := gf_tube_sub φ t₀ Z O' m₀ hO
    (fun j => cls φ t₀ Z m₀ O' j = .medium ∧ ¬ AddMedium φ t₀ Z m₀ O' j) u₁ u₂ B U z
  have hmq0 := gf_mq_tube hN1 (eB lStar) z u₁ (u₂ - u₁) U hU (by linarith) hlen
  have hmq : (N : ℝ) * gt_mq ⟨z, u₁, u₂ - u₁, B, U⟩ ≤ C₀ * (N : ℝ) ^ (1 + eh0 + 2 * eB lStar) :=
    hmq0.trans (mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg (by positivity) _))
  have hg : GtBox N ⟨z, u₁, u₂ - u₁, B, U⟩ :=
    gf_box_tube hN1 z u₁ u₂ B U hz hu₁ hu₁₂ hu₂ hB0 hBU hB8 hU5
  have hcount := gf_count_dir φ t₀ Z O' m₀ C₀ (1 + eh0 + 2 * eB lStar) bm hM _ hg hmq
  refine le_trans (Finset.card_le_card hsub1) (le_trans (Finset.card_le_card ?_) hcount)
  intro j hj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  exact ⟨hj.1, hj.2.1, gf_cls_med_dir φ t₀ Z m₀ O' j hj.2.2.1.1 hj.2.2.1.2, hj.2.2.2⟩

/-- The mixed tubes of all medium labels, width `10⁴ midWidth`: direct and additional medium. -/
lemma gf_tracks_mid {N : ℕ} (hN : 2 ≤ N) (φ : ℝ → ℝ → Phase → Phase) (t₀ : ℝ) (Z : Config N)
    (O' : Finset (Fin N)) (m₀ : ℕ) (c C₀ : ℝ) (bm bp bc : ℕ) (hc : 1 ≤ c)
    (hC : (10 : ℝ) ^ 13 * (1 + c ^ 3) ≤ C₀)
    (hO : ∀ i, i ∉ O' → (group φ t₀ Z i).card ≤ m₀)
    (hM : gf_ChainH φ t₀ Z O' m₀ (gt_RDm φ N t₀) C₀ (1 + eh0 + 2 * eB lStar) bm)
    (hP : gf_PairH φ t₀ Z O' m₀ (gt_RC φ N t₀) (gt_RDs φ N t₀) C₀ (1 + eh0 + 2 * eB lStar) bp)
    (hV : gf_VelH φ t₀ Z O' C₀ (1 + eh0 + 2 * eb) bc)
    (hgv : ∀ i j k : Fin N, j ∈ group φ t₀ Z i → (group φ t₀ Z i).card ≤ m₀ →
      (Z j, Z k) ∈ gt_RC φ N t₀ → ‖(Z i).2 - (Z k).2‖ ≤ c * sc eU N)
    (hsp8 : ∀ k, k ∉ O' → ‖(Z k).2‖ ≤ (N : ℝ) ^ 8) (hc8 : c ≤ (N : ℝ) ^ 8)
    (hS2 : 10000 * sc ehe N ≤ sc eWr N) (hS3 : 10000 * sc ehe N ≤ c * sc eU N)
    (hlbE : 1 / (N : ℝ) ^ 8 ≤ sc ehe N) (hlbA : 1 / (N : ℝ) ^ 8 ≤ sc (eB aStar) N)
    (u₁ u₂ U : ℝ) (z : Phase) (hU : 0 < U) (hUw : sc eWr N ≤ U) (hl : 0 ≤ u₂ - u₁)
    (hu₁ : 0 ≤ u₁) (hu₁₂ : u₁ ≤ u₂) (hu₂ : u₂ ≤ 3 * sc eH N) (hlen : (u₂ - u₁) * U ≤ sc ehe N)
    (hz : ‖z.1‖ + ‖z.2‖ ≤ (N : ℝ) ^ 7) (hU5 : U ≤ (N : ℝ) ^ 5) :
    (tubeCount φ t₀ Z (live O' fun j => cls φ t₀ Z m₀ O' j = .medium) (Icc u₁ u₂)
        (10000 * midWidth N U) U z).card ≤ bm + bp * bc := by
  have hN1 : 1 ≤ N := by omega
  have hc0 : 0 ≤ c := by linarith
  have hR0 : c * sc eU N ≤ (N : ℝ) ^ 8 :=
    (mul_le_of_le_one_right hc0 (gf_sc_le_one hN1 gf_nf5)).trans hc8
  have hmidpos : 0 < midWidth N U := gf_midWidth_pos hN1 hU
  set B := 10000 * midWidth N U with hBdef
  have hB0 : 0 < B := by rw [hBdef]; positivity
  have hB8 : 1 / (N : ℝ) ^ 8 ≤ B := by
    have := gf_mid_lb hN1 U hU hlbE hlbA
    rw [hBdef]; linarith
  have hmid_le : midWidth N U ≤ sc ehe N := gf_midWidth_le_he N U
  have hBe : B ≤ 10000 * sc ehe N := by rw [hBdef]; linarith
  have hBU : B ≤ U := hBe.trans (hS2.trans hUw)
  have hBR : B ≤ c * sc eU N := hBe.trans hS3
  have hsub1 := gf_tube_sub φ t₀ Z O' m₀ hO (fun j => cls φ t₀ Z m₀ O' j = .medium) u₁ u₂ B U z
  have hmq0 := gf_mq_mid hN1 z u₁ (u₂ - u₁) U hU hl (by linarith [hlen] : (u₂ - u₁) * U ≤ sc ehe N)
  have hmq : (N : ℝ) * gt_mq ⟨z, u₁, u₂ - u₁, B, U⟩ ≤ C₀ * (N : ℝ) ^ (1 + eh0 + 2 * eB lStar) := by
    have h13 : (10 : ℝ) ^ 13 ≤ C₀ := le_trans (by nlinarith [pow_nonneg hc0 3]) hC
    exact hmq0.trans (mul_le_mul_of_nonneg_right h13 (Real.rpow_nonneg (by positivity) _))
  have hg : GtBox N ⟨z, u₁, u₂ - u₁, B, U⟩ :=
    gf_box_tube hN1 z u₁ u₂ B U hz hu₁ hu₁₂ hu₂ hB0 hBU hB8 hU5
  have hdir := gf_count_dir φ t₀ Z O' m₀ C₀ (1 + eh0 + 2 * eB lStar) bm hM _ hg hmq
  have hvel : (N : ℝ) * ((( u₂ - u₁) * U / B + 1) * B ^ 3 * (min (min 1 U) (c * sc eU N)) ^ 3) ≤
      C₀ * (N : ℝ) ^ (1 + eh0 + 2 * eb) := by
    have h := gf_vel_mid hN1 (u₂ - u₁) U (c * sc eU N) c hU hl hlen
      (mul_nonneg hc0 (gf_sc_pos hN1 _).le) hc le_rfl
    exact h.trans (mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg (by positivity) _))
  have hadd := gf_count_add φ t₀ Z O' m₀ C₀ (1 + eh0 + 2 * eB lStar) (1 + eh0 + 2 * eb) bp bc
    (c * sc eU N) hP hV hgv hsp8 hR0 ⟨z, u₁, u₂ - u₁, B, U⟩ hg hmq hBR hvel
  refine le_trans (Finset.card_le_card hsub1) (le_trans (Finset.card_le_card ?_)
    (le_trans (Finset.card_union_le _ _) (Nat.add_le_add hdir hadd)))
  intro j hj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hj ⊢
  rcases gf_cls_med φ t₀ Z m₀ O' j hj.2.2.1 with h | h
  · exact Or.inl ⟨hj.1, hj.2.1, h, hj.2.2.2⟩
  · exact Or.inr ⟨hj.1, hj.2.1, h, hj.2.2.2⟩

/-- The additional medium tubes, width `K max(sc(eB lStar), sc(eb)/U)` (`K` a constant). -/
lemma gf_tracks_add {N : ℕ} (hN : 2 ≤ N) (φ : ℝ → ℝ → Phase → Phase) (t₀ : ℝ) (Z : Config N)
    (O' : Finset (Fin N)) (m₀ : ℕ) (K c C₀ : ℝ) (bp bc : ℕ) (hK : 0 < K) (hc : 1 ≤ c)
    (hC1 : 2 * (1 + K) * K ^ 2 ≤ C₀) (hC2 : (1 + K) * K ^ 2 * (c ^ 3 + c) ≤ C₀)
    (hO : ∀ i, i ∉ O' → (group φ t₀ Z i).card ≤ m₀)
    (hP : gf_PairH φ t₀ Z O' m₀ (gt_RC φ N t₀) (gt_RDs φ N t₀) C₀ (1 + eh0 + 2 * eB lStar) bp)
    (hV : gf_VelH φ t₀ Z O' C₀ (1 + eh0 + 2 * eb) bc)
    (hgv : ∀ i j k : Fin N, j ∈ group φ t₀ Z i → (group φ t₀ Z i).card ≤ m₀ →
      (Z j, Z k) ∈ gt_RC φ N t₀ → ‖(Z i).2 - (Z k).2‖ ≤ c * sc eU N)
    (hsp8 : ∀ k, k ∉ O' → ‖(Z k).2‖ ≤ (N : ℝ) ^ 8) (hc8 : c ≤ (N : ℝ) ^ 8)
    (hS4 : K * sc (eB lStar) N ≤ sc eUm N) (hS5 : K * sc eb N ≤ sc (2 * eUm) N)
    (hS6 : K * sc eh0 N ≤ c * sc eU N) (hlbK : 1 / (N : ℝ) ^ 8 ≤ K * sc (eB lStar) N)
    (u₁ u₂ U : ℝ) (z : Phase) (hU : 0 < U) (hUm : sc eUm N ≤ U) (hl : 0 ≤ u₂ - u₁)
    (hu₁ : 0 ≤ u₁) (hu₁₂ : u₁ ≤ u₂) (hu₂ : u₂ ≤ 3 * sc eH N) (hlen : (u₂ - u₁) * U ≤ sc eh0 N)
    (hz : ‖z.1‖ + ‖z.2‖ ≤ (N : ℝ) ^ 7) (hU5 : U ≤ (N : ℝ) ^ 5) :
    (tubeCount φ t₀ Z (live O' fun j => AddMedium φ t₀ Z m₀ O' j) (Icc u₁ u₂)
        (K * max (sc (eB lStar) N) (sc eb N / U)) U z).card ≤ bp * bc := by
  have hN1 : 1 ≤ N := by omega
  have hc0 : 0 ≤ c := by linarith
  have hR0 : c * sc eU N ≤ (N : ℝ) ^ 8 :=
    (mul_le_of_le_one_right hc0 (gf_sc_le_one hN1 gf_nf5)).trans hc8
  set B := K * max (sc (eB lStar) N) (sc eb N / U) with hBdef
  have hB0 : 0 < B := mul_pos hK (lt_max_of_lt_left (gf_sc_pos hN1 _))
  have hB8 : 1 / (N : ℝ) ^ 8 ≤ B :=
    hlbK.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) hK.le)
  have hBU : B ≤ U := by
    rw [hBdef]; exact gf_B_le_U hN1 K hK U hU hUm hS4 hS5
  have hBR : B ≤ c * sc eU N := (gf_B_le_add hN1 K hK U hU hUm).trans hS6
  have hmq0 := gf_mass_add hN1 K hK z u₁ (u₂ - u₁) U hl hU hUm hlen
  have hmq : (N : ℝ) * gt_mq ⟨z, u₁, u₂ - u₁, B, U⟩ ≤ C₀ * (N : ℝ) ^ (1 + eh0 + 2 * eB lStar) :=
    hmq0.trans (mul_le_mul_of_nonneg_right hC1 (Real.rpow_nonneg (by positivity) _))
  have hg : GtBox N ⟨z, u₁, u₂ - u₁, B, U⟩ :=
    gf_box_tube hN1 z u₁ u₂ B U hz hu₁ hu₁₂ hu₂ hB0 hBU hB8 hU5
  have hvel : (N : ℝ) * ((( u₂ - u₁) * U / B + 1) * B ^ 3 * (min (min 1 U) (c * sc eU N)) ^ 3) ≤
      C₀ * (N : ℝ) ^ (1 + eh0 + 2 * eb) := by
    have h := gf_vel_add hN1 K hK c hc (u₂ - u₁) U (c * sc eU N) hl hU hUm hlen
      (mul_nonneg hc0 (gf_sc_pos hN1 _).le) le_rfl
    exact h.trans (mul_le_mul_of_nonneg_right hC2 (Real.rpow_nonneg (by positivity) _))
  have hcount := gf_count_add φ t₀ Z O' m₀ C₀ (1 + eh0 + 2 * eB lStar) (1 + eh0 + 2 * eb) bp bc
    (c * sc eU N) hP hV hgv hsp8 hR0 ⟨z, u₁, u₂ - u₁, B, U⟩ hg hmq hBR hvel
  have hsub1 := gf_tube_sub φ t₀ Z O' m₀ hO (fun j => AddMedium φ t₀ Z m₀ O' j) u₁ u₂ B U z
  calc (tubeCount φ t₀ Z (live O' fun j => AddMedium φ t₀ Z m₀ O' j) (Icc u₁ u₂) B U z).card
      ≤ _ := Finset.card_le_card hsub1
    _ ≤ bp * bc := hcount

end ChaosF.Proofs
